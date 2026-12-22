module
import all RamseyC11.EightEdgeEars.Part01
import all RamseyC11.CliqueEarChecking

import all RamseyC11.EightEdgeEars.Part02Segment006


section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group13_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w84, none, some w2561, some w152, none, none, none,
  some w26, some w2, some w769, some w83, none, some w549, some w151, some w50, none, none, none, none,
  some w1010, some w2034, none, some w2045, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, none, none, none, none, none, none, some w31, none, some w6566,
  none, none, none, none, none, none, none, none, some w34, some w905, some w2266, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w202, some w3974, none, some w290,
  some w9362, none, none, none, none, some w51, some w203, some w2076, none, some w292, some w124, some w88,
  none, none, none, none, some w3145, some w2288, none, some w4360, some w6159, some w93, none, none,
  none, none, some w201, some w82, none, some w407, some w343, none, none, none, none, none,
  none, some w239, some w86, some w1692, some w4366, some w929, none, none, none, none, none, none,
  some w232, some w90, some w774, some w943, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1866, some w1165, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w11169
]
private def group13_pathWords0 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 434991899425, 0, 591167648305, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 434991899410, 0, 591146538610,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562595, 435043201555, 0,
  591167648275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591163238245, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591146415190, 654748918870, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 22675039009, 27190200097, 0, 36344996641,
  41411834417, 0, 0, 0, 0, 18630613554, 22675038994, 27793178930, 0,
  36344996626, 40926265650, 45507564562, 0, 0, 0, 0, 22726341139, 27793178915,
  0, 36947978019, 41411834387, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650949, 40921807429, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45507286102, 0, 0,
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
  0, 0, 0, 0, 0, 2267223126, 2586973270, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587964024
]⟩

private def group13_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451315114511, group13_pathWords0, 3, [5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group13_pathWords0.checked 18451315114511 = true from checked_of_cells (cells := group13_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w84, none, some w2561, some w152, some w11, none, none,
  none, some w2, none, some w83, none, none, some w151, none, none, none, none, none,
  some w195, some w2034, none, some w2045, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w905, some w2266, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w202, some w3974, none, some w290,
  some w79, some w41, none, none, some w17, some w51, some w203, some w692, none, some w292, some w1201, none,
  none, none, none, none, some w3145, some w554, none, some w4360, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w407, some w343, none, none, none, none, none,
  none, some w87, some w21, some w1692, some w4366, none, none, none, none, none, none, none,
  some w96, some w23, some w4611, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140, some w612, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1867
]
private def group13_pathWords1 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 434991899425, 0, 591167648305, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 435043201555, 0,
  591167648275, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146415190, 654748918870, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 22675039009, 27190200097, 0, 36344996641,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  36344996626, 40926267954, 0, 0, 0, 0, 0, 22726341139, 27793179155,
  0, 36947978019, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650949, 40921807429, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390601302, 0, 0, 0,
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
  0, 0, 0, 0, 0, 2309170262, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911864
]⟩

private def group13_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451315114519, group13_pathWords1, 3, [5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group13_pathWords1.checked 18451315114519 = true from checked_of_cells (cells := group13_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w7447, none, none, some w152, some w11, none, none,
  none, some w2, none, none, none, none, some w151, none, none, none, none, some w3301,
  some w195, some w2552, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, some w3881, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w414, some w274, some w14, some w302, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w26332, some w5526, some w554, none, none, none, none, none, none,
  none, none, some w432, some w22, none, none, none, none, none, none, none, none,
  none, some w146, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14473, some w23626,
  some w3806, some w4312, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w23627, some w23767, some w9115, none, none,
  none, none, none, none, none, none, some w3510, some w472, none, none, none, none,
  none, none, none, none, none, some w1787
]
private def group13_pathWords2 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 435815072305, 0, 0, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  654820287250, 0, 0, 0, 0, 320385470995, 371390562835, 435815072275, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 654820119460, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729120289, 18648507169, 23211909921, 27238441761, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 20024087059, 23498211859, 27793179155,
  0, 0, 0, 0, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793174821, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983069985, 1251505441, 1468637985, 1733600033, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1251505443, 1468638243,
  1737073699, 0, 0, 0, 0, 0, 0, 0, 0,
  1468637988, 1737073444, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073445
]⟩

private def group13_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451315311255, group13_pathWords2, 2, [0, 2, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group13_pathWords2.checked 18451315311255 = true from checked_of_cells (cells := group13_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w7447, none, some w2561, some w152, some w11, none, none,
  none, some w2, none, none, none, none, some w151, none, none, none, none, none,
  some w195, some w2552, none, some w2045, none, some w0, none, none, none, none, some w7, some w155,
  none, some w97, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w2266, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, none, some w290,
  some w4602, some w41, none, none, some w17, some w273, some w15, some w303, none, some w292, some w5030, none,
  none, none, none, none, some w5526, some w554, none, some w28148, some w16, some w333, none, none,
  none, none, some w432, some w22, none, some w407, some w343, none, none, none, none, none,
  none, some w87, some w21, some w284, some w4366, none, none, none, none, none, none, none,
  some w96, some w23, some w8573, none, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4312, none, some w12565, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140, some w612, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w5499
]
private def group13_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 435815072305, 0, 591167648305, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 435815072275, 0,
  591167648275, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 654748918870, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 0, 36344996641,
  40925176609, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  36344996626, 40925176594, 0, 0, 0, 0, 0, 23498211859, 27793179155,
  0, 36947980819, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 40921807429, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40921965654, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1733600033, 0,
  2270470945, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586985848
]⟩

private def group13_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451315376663, group13_pathWords3, 3, [0, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group13_pathWords3.checked 18451315376663 = true from checked_of_cells (cells := group13_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w1927, none, some w1752, some w152, some w11, none, none,
  none, some w2, none, some w1926, none, some w1751, some w151, none, none, none, none, none,
  some w195, some w2552, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, none, none, none, none, none, none, some w4, none, some w2265,
  none, none, none, none, none, none, none, none, some w5, some w11725, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w2250, some w302, none, some w11453,
  some w3167, some w41, none, none, some w17, some w273, some w2331, some w303, none, some w11452, some w3290, none,
  none, none, none, none, some w5526, some w554, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, some w6935, some w5853, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, some w11044, none,
  none, some w4312, none, none, none, some w5507, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w9115, none, none,
  none, some w8465, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17824
]
private def group13_pathWords4 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 435043201825, 0, 591167648545, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 435043201810, 0, 591167648530,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 435815072275, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591164159845, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591164159830, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 22726341409, 27238441761, 0, 36947981089,
  41411834657, 45507564577, 0, 0, 15729124674, 18648507154, 22726341394, 27238441746, 0,
  36947981074, 41411834642, 0, 0, 0, 0, 0, 23498211859, 27793179155,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947769189, 41408345957, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 931767329, 0, 0, 1733600033, 0,
  0, 0, 2757128993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1737073699, 0, 0, 0, 2844218403, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2753640278
]⟩

private def group13_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451315442199, group13_pathWords4, 3, [0, 2, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group13_pathWords4.checked 18451315442199 = true from checked_of_cells (cells := group13_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w592, none, some w627, none, some w152, some w13, none, none,
  none, some w2, some w591, none, none, none, some w151, some w12, none, none, none, none,
  some w195, none, some w4024, none, some w3725, some w0, none, none, none, none, some w7, none,
  none, none, some w62, none, none, none, none, none, none, some w4, none, none,
  some w32214, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w3879, some w325, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4766, none, none, none, some w5541, none,
  some w80, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6120, none, some w16, some w5044, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w35, some w2028, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17216, none,
  none, none, some w7789, none, some w193, some w11198, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6852, none,
  some w4546, some w25259, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group13_pathWords5 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390563105, 0, 508219267105, 0, 654820287265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 0, 0, 0,
  654820287250, 728121033490, 0, 0, 0, 0, 371390562835, 0, 508226535955,
  0, 662589374995, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662550251365, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 653392495975, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15642032161, 0, 0, 0, 31764158497, 0,
  40926266145, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  31764158499, 0, 40926265875, 44114084371, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41390589287, 45502121319, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 878082081, 0, 0, 0, 2023375649,
  0, 2557891617, 2757130273, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2023375379, 0, 2557891619, 2757130275, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group13_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451318981175, group13_pathWords5, 2, [0, 2, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group13_pathWords5.checked 18451318981175 = true from checked_of_cells (cells := group13_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w4842, some w5612, none, some w152, some w11, none, none,
  none, some w2, none, none, none, none, some w151, none, none, none, none, some w3301,
  some w195, some w3560, some w4024, none, some w3725, some w0, none, none, none, none, some w7, some w109,
  none, none, some w62, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w3879, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w5516, some w213, some w5239, some w14, some w6115, some w5541, some w290,
  some w5036, some w41, none, none, some w17, some w51, some w15, none, none, some w292, some w1201, none,
  none, none, none, some w5240, some w1024, some w554, some w5821, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w7908, some w584, some w326, none, none, none, none,
  none, some w146, some w21, none, some w282, none, none, none, none, none, none, none,
  some w159, some w23, some w5564, none, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1814, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w3263
]
private def group13_pathWords6 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 444690879025, 508226535985, 0, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  654820287250, 0, 0, 0, 0, 320385470995, 371390562835, 444690878995, 508226535955,
  0, 662589374995, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 653392495975, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10861496881, 15729124641, 20024091937, 23211909921, 27793179937, 31764158497, 36344996641,
  41411835937, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36344996626, 40926267954, 0, 0, 0, 0, 20024091939, 23211910179, 27793179155,
  32374018579, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36344828836, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40837030998, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985258273,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586912103
]⟩

private def group13_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451318981271, group13_pathWords6, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group13_pathWords6.checked 18451318981271 = true from checked_of_cells (cells := group13_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w1488, some w1, some w1235, some w415, some w1262, some w5612, none, some w152, some w11, none, none,
  none, some w1234, none, some w1261, none, none, some w151, none, none, none, none, none,
  some w195, none, some w4024, none, some w3725, some w0, none, none, none, none, some w7, none,
  some w30901, none, some w62, some w67, none, none, none, none, none, some w1471, none, none,
  none, none, none, none, none, none, none, none, some w1492, none, some w32218, none,
  none, none, none, none, none, none, none, some w1493, some w3879, none, none, none,
  none, none, none, none, none, none, some w1530, none, none, none, none, none,
  none, none, none, none, none, some w1563, none, none, none, none, none, none,
  none, none, none, none, none, some w5516, some w4766, some w26310, some w14, some w1764, some w1976, some w290,
  some w1905, some w141, none, none, some w17, some w2249, some w15, some w4998, some w1975, some w292, some w1201, some w142,
  none, none, none, none, some w1024, some w554, some w6120, none, some w16, some w5044, none, none,
  none, none, some w73, some w22, some w2077, none, some w162, some w365, none, none, none, none,
  none, some w3529, some w2445, none, some w282, none, none, none, none, none, none, none,
  some w3533, some w2602, some w5564, some w29438, none, none, none, none, none, none, none, some w4167,
  some w2345, some w1389, none, none, none, none, none, none, none, none, some w4376, some w2347,
  none, none, none, none, none, none, none, none, none, some w4621, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w772, some w3963, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25252
]
private def group13_pathWords7 : PathTable 10 := ⟨#[
  0, 157463045425, 251665994785, 320385471265, 371390562865, 444690879265, 508226535985, 0, 654820287265,
  728121033265, 0, 0, 0, 320385471250, 0, 444690879250, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 508226535955,
  0, 662589374995, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508199864740, 0, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690866485, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517984097110, 0, 662585813110, 0, 0, 0, 0,
  0, 0, 0, 0, 591164159335, 653392495975, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662533527160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 704931784585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10861496881, 15642032161, 19920222241, 23211909921, 27793179185, 32374018849, 36344996641,
  41395058721, 45507564321, 0, 0, 15729124674, 20024091954, 23211909906, 27793179954, 32374018834,
  36344996626, 40926267954, 45507564306, 0, 0, 0, 0, 23211910179, 27793179155,
  31764158499, 0, 40926265875, 44114084371, 0, 0, 0, 0, 23211909924,
  27793174820, 31763109924, 0, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793179189, 32374006069, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32374006614, 36947759958, 40837030998, 44110522486, 0, 0,
  0, 0, 0, 0, 0, 36947768679, 41408345447, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 41408484984, 44058236536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44060469129, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2557891361, 2740353057, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2756907657
]⟩

private def group13_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451318981399, group13_pathWords7, 3, [0, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group13_pathWords7.checked 18451318981399 = true from checked_of_cells (cells := group13_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, none, some w4027, none, some w152, some w11, none, none,
  none, some w2, none, none, none, none, some w151, none, none, none, none, none,
  some w195, none, some w3082, none, some w3725, some w0, none, none, none, none, some w7, none,
  some w72, none, some w62, none, none, none, none, none, none, some w4, none, none,
  some w3089, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w3879, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w5516, some w4766, some w6445, some w14, some w1764, some w5262, some w290,
  some w5036, some w41, none, none, some w17, some w51, some w15, none, none, some w292, some w1201, none,
  none, none, none, some w4139, some w1024, some w554, some w6473, some w4797, some w16, some w5044, none, none,
  none, none, some w73, some w22, some w582, some w266, some w584, some w326, none, none, none, none,
  none, some w87, some w21, some w5552, some w6492, none, none, none, none, none, none, none,
  some w96, some w23, some w5564, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w23728, none, none, none, some w3381, none,
  none, none, none, none, none, none, none, none, some w14684
]
private def group13_pathWords8 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 0, 517984313905, 0, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 517984313875,
  0, 662589374995, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654816918085, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 653392495975, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10861496881, 15642032161, 20024091185, 23211909921, 27793179185, 32374019617, 36344996641,
  41411835937, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36344996626, 40926267954, 0, 0, 0, 0, 20024091155, 23211910179, 27793179155,
  32374019619, 36947976723, 40926265875, 44114084371, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36341627461, 40926067269, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40837030998, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450714020, 0, 0, 0, 2586912340, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2552314437
]⟩

private def group13_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451318983191, group13_pathWords8, 3, [3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group13_pathWords8.checked 18451318983191 = true from checked_of_cells (cells := group13_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3555, none, some w2361, none, some w152, some w11, none, none,
  none, some w2, some w3554, none, some w2360, none, some w151, none, none, none, none, none,
  some w195, none, some w4024, none, some w3725, some w0, none, none, none, none, some w7, none,
  none, none, some w62, none, none, none, none, none, none, some w4, some w30874, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w3879, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w25860, some w6089, some w2881, some w14, some w1764, some w5541, some w2983,
  some w7397, some w41, none, none, some w17, some w2880, some w15, none, some w4585, some w2982, some w1201, none,
  none, none, none, none, some w1024, some w554, some w6120, none, some w16, some w5044, none, none,
  none, none, some w73, some w22, some w27163, none, some w584, some w165, none, none, none, none,
  none, some w87, some w21, some w6140, some w160, some w475, none, none, none, none, none, none,
  some w5007, some w23, some w5564, none, none, none, none, none, none, none, none, some w5021,
  some w35, some w29444, none, none, none, none, none, none, none, none, some w28844, some w37,
  none, none, none, none, none, none, none, none, none, some w29445, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1814, none, some w7810, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w14719
]
private def group13_pathWords9 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 363621475105, 0, 517984314145, 0, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 363621475090, 0, 517984314130, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 508226535955,
  0, 662589374995, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 507630885445, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 653392495975, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10899183153, 14621975585, 20024091425, 23211909921, 27793179185, 31764158497, 36947976993,
  40926159905, 45507564577, 0, 0, 15729124674, 20024091410, 23211909906, 0, 32374019634,
  36947976978, 40926267954, 0, 0, 0, 0, 0, 23211910179, 27793179155,
  31764158499, 0, 40926265875, 44114084371, 0, 0, 0, 0, 23211909924,
  27793174820, 31726930340, 0, 41392043604, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947759973, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32374006070, 36946650198, 40837030998, 0, 0, 0,
  0, 0, 0, 0, 0, 36947759975, 41390589287, 44113793671, 0,
  0, 0, 0, 0, 0, 0, 0, 41411817768, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44113793673, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985258273,
  0, 2588238625, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2588021607
]⟩

private def group13_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451318985239, group13_pathWords9, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group13_pathWords9.checked 18451318985239 = true from checked_of_cells (cells := group13_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w5612, none, some w152, some w11, none, none,
  none, some w2, some w136, none, none, none, some w151, none, none, none, none, none,
  some w195, none, some w4024, none, some w3725, some w0, none, none, none, none, some w7, none,
  none, none, some w62, none, none, none, none, none, none, some w4, some w211, none,
  some w1101, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w3879, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w599, none, some w14, none, some w5541, none,
  some w4605, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w26457, none, some w27184, none, some w16, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w21, none, some w2547, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w28455, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23434, none,
  some w23715, none, some w1814, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w12484, none, some w6852, none,
  some w12620, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1139, none, some w14684, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w3959
]
private def group13_pathWords10 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 508226535985, 0, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 508226535955,
  0, 662589374995, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 662249698885, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 653392495975, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124385, 0, 23211909921, 0, 31764158497, 0,
  40926225185, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 23163666963, 0,
  31753601555, 0, 40926265875, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373936709, 0, 41392043589, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40837031015, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 977696801, 0, 1447729185, 0, 1985258273,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1416069651,
  0, 2023375379, 0, 2557886995, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333, 0, 2552314437, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586911847
]⟩

private def group13_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451318989335, group13_pathWords10, 2, [0, 2, 4, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group13_pathWords10.checked 18451318989335 = true from checked_of_cells (cells := group13_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells11 : List (Option (WordWitness 10)) := [
  none, none, some w30125, some w3, none, none, some w5612, none, some w152, none, none, none,
  some w30115, some w2, none, some w6192, none, some w5621, some w151, none, none, none, none, some w1369,
  none, some w5608, some w4024, some w5901, some w3725, none, none, none, none, none, some w30393, none,
  none, some w311, some w62, some w2134, none, none, none, none, none, some w30641, none, none,
  none, none, none, none, none, none, none, none, some w30806, none, some w7003, none,
  none, none, none, none, none, none, none, none, some w3879, none, none, none,
  none, none, none, none, none, none, some w32221, none, none, none, none, none,
  none, none, none, none, none, some w32660, none, none, none, none, none, none,
  none, none, none, none, none, some w5516, some w4766, some w139, some w14, some w18286, some w5541, some w290,
  some w5036, some w15412, none, none, none, some w51, some w15, some w7322, none, some w292, some w15347, none,
  none, none, none, none, some w18183, some w15014, some w6120, some w7380, some w15346, some w5044, none, none,
  none, none, some w26478, some w26792, none, some w1820, some w928, some w3549, none, none, none, none,
  none, some w26845, some w27044, some w958, some w10268, some w8631, none, none, none, none, none, none,
  some w27290, some w27638, some w5564, none, none, none, none, none, none, none, none, some w18544,
  some w28463, none, none, none, none, none, none, none, none, none, some w28845, some w29450,
  none, none, none, none, none, none, none, none, none, some w29448, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23832, none, none,
  some w24871, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w24648
]
private def group13_pathWords11 : PathTable 10 := ⟨#[
  0, 0, 217057613425, 298089816865, 0, 0, 508226535985, 0, 654820287265,
  0, 0, 0, 212438657410, 298089816850, 0, 435043201330, 0, 591167648050,
  654820287250, 0, 0, 0, 0, 298082011555, 0, 435043201315, 508226535955,
  591167648035, 662589374995, 0, 0, 0, 0, 0, 371266324900, 0,
  0, 591147398740, 662249698900, 728033752660, 0, 0, 0, 0, 0,
  442703059525, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 486179185750, 0, 654733190230, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 653392495975, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662589346600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 705824895625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10861496881, 15642032161, 18630613553, 23211909921, 27190198833, 31764158497, 36344996641,
  41411835937, 44114084401, 0, 0, 0, 18630613554, 23211909906, 27190200082, 0,
  36344996626, 41411834162, 0, 0, 0, 0, 0, 22726340899, 27190198803,
  31764158499, 36947978003, 41411834147, 44114084371, 0, 0, 0, 0, 23211414436,
  27668941220, 0, 36946671188, 41391584852, 45502002772, 0, 0, 0, 0,
  0, 27785247301, 30386199109, 36946712421, 40920824389, 45502109541, 0, 0, 0,
  0, 0, 0, 32247096406, 36257899606, 40837030998, 0, 0, 0,
  0, 0, 0, 0, 0, 34917205351, 40839562599, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41411834152, 44114055976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44114055817, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1699387427, 0, 0, 2588239635, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2552472662
]⟩

private def group13_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451319013895, group13_pathWords11, 3, [2, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group13_pathWords11.checked 18451319013895 = true from checked_of_cells (cells := group13_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w2689, some w5612, some w2561, some w152, some w11, none, none,
  none, some w2, none, none, none, none, some w151, none, none, none, none, none,
  some w195, some w2034, some w4024, some w2045, some w3725, some w0, none, none, none, none, some w7, none,
  none, some w97, some w62, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w2266, none,
  none, none, none, none, none, none, none, some w6, some w3879, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4766, none, none, none, some w5541, some w290,
  some w5036, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6120, some w4360, some w16, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w9959, none,
  none, none, some w1814, some w751, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6852, some w1223,
  some w4546, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17493, some w1307, none, none, none, none, none, none, none,
  none, none, some w24874
]
private def group13_pathWords12 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 435043201585, 508226535985, 591167648305, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 435043201555, 508226535955,
  591167648275, 662589374995, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654748918870, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 653392495975, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15642032161, 0, 0, 0, 31764158497, 36344996641,
  41411835937, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  31764158499, 36947978019, 40926265875, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 977626913, 0, 0, 0, 1985258273,
  2271560241, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2023375379, 2271560211, 2557891619, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2184856935, 2586985831, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2588239656
]⟩

private def group13_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451319046679, group13_pathWords12, 2, [0, 2, 6, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group13_pathWords12.checked 18451319046679 = true from checked_of_cells (cells := group13_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w30102, some w1, some w3, some w415, some w1927, some w5612, some w1752, some w152, some w11, none, none,
  none, some w2, none, some w1926, none, some w1751, some w151, none, none, none, none, none,
  some w195, none, some w4024, none, some w3725, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w1191, none, none, none, none, none, some w4, none, some w2265,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, some w3879, none, none, none,
  none, none, none, none, none, none, some w32222, none, none, none, none, none,
  none, none, none, none, none, some w32663, none, none, none, none, none, none,
  none, none, none, none, none, some w5516, some w4766, some w139, some w2250, some w26747, some w5541, some w290,
  some w3167, some w41, none, none, some w17, some w51, some w2331, some w7323, none, some w292, some w3290, none,
  none, none, none, none, some w1024, some w554, some w6120, none, some w16, some w5044, none, none,
  none, none, some w73, some w22, none, none, some w1921, some w2399, none, none, none, none,
  none, some w87, some w21, some w6935, some w5853, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w28846, some w29453,
  none, none, none, none, none, none, none, none, none, some w29454, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w193, some w5507, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w11197
]
private def group13_pathWords13 : PathTable 10 := ⟨#[
  0, 174386931505, 251665994785, 298089816865, 371390562865, 435043201825, 508226535985, 591167648545, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 435043201810, 0, 591167648530,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 508226535955,
  0, 662589374995, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690797125, 0, 591164159845, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 653392495975, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662589354280, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 705825018505,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10861496881, 15642032161, 18630613553, 22726341409, 27189803041, 31764158497, 36344996641,
  41411834657, 45507564577, 0, 0, 15729124674, 18630613554, 22726341394, 27190200114, 0,
  36344996626, 41411834642, 0, 0, 0, 0, 0, 23211910179, 27793179155,
  31764158499, 0, 40926265875, 44114084371, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 40837019220, 45502133844, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947769189, 41408345957, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41411834664, 44114063656,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44114064009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2557891617, 2757128993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2753640329
]⟩

private def group13_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451319112215, group13_pathWords13, 3, [0, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group13_pathWords13.checked 18451319112215 = true from checked_of_cells (cells := group13_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w84, some w5612, none, some w152, some w11, none, none,
  none, some w2, none, some w83, none, none, some w151, none, none, none, none, none,
  some w195, none, some w4024, none, some w3725, some w0, none, none, none, none, some w7, none,
  none, none, some w62, none, none, none, none, none, none, some w4, none, some w127,
  some w19745, none, none, none, none, none, none, none, some w5, none, some w260, none,
  none, none, none, none, none, none, none, some w6, some w3879, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w5516, some w4766, some w139, some w202, some w1764, some w5541, some w290,
  some w5036, some w41, none, none, some w17, some w51, some w203, some w692, none, some w292, some w1201, none,
  none, none, none, none, some w1024, some w554, some w6120, none, some w16, some w5044, none, none,
  none, none, some w73, some w22, none, none, some w584, some w326, none, none, none, none,
  none, some w87, some w21, some w1066, some w1922, none, none, none, none, none, none, none,
  some w96, some w23, some w3288, some w3411, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1814, none, some w7805, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w17641
]
private def group13_pathWords14 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 434991899425, 508226535985, 0, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 508226535955,
  0, 662589374995, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 653392496485, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249698390, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 653392495975, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10861496881, 15642032161, 18630613553, 22675039009, 27793179185, 31764158497, 36344996641,
  41411835937, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  36344996626, 40926267954, 0, 0, 0, 0, 0, 23211910179, 27793179155,
  31764158499, 0, 40926265875, 44114084371, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 41390606149, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41392043094, 43774407766, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985258273,
  0, 2557780769, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552314439
]⟩

private def group13_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451319243287, group13_pathWords14, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group13_pathWords14.checked 18451319243287 = true from checked_of_cells (cells := group13_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w7447, some w5612, none, some w152, some w11, none, none,
  none, some w2, none, none, none, none, some w151, none, none, none, none, none,
  some w195, some w2552, some w4024, none, some w3725, some w0, none, none, none, none, some w7, some w155,
  none, none, some w62, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w31833, none,
  none, none, none, none, none, none, none, some w6, some w3879, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w414, none, none, some w302, some w5541, none,
  some w4602, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w554, some w27121, none, some w16, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w96, none, some w5564, none, none, none, none, none, none, none, none, none,
  some w28454, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23429, none,
  none, some w4312, some w1814, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w9115, some w6852, none,
  some w11154, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w17443, none, some w612, none, none, none, none, none,
  none, none, none, none, some w3647
]
private def group13_pathWords15 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 435815072305, 508226535985, 0, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 435815072275, 508226535955,
  0, 662589374995, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 653392495990, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 653392495975, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729120289, 0, 0, 27238441761, 31764158497, 0,
  40925176609, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 27793179155,
  31485166099, 0, 40926265875, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 0, 40837030998, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40837030999, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 977631265, 0, 0, 1733600033, 1985258273,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1737073699, 2023375379, 0, 2557821459, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2015601750, 0, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586911831
]⟩

private def group13_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451319505431, group13_pathWords15, 2, [0, 2, 5, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group13_pathWords15.checked 18451319505431 = true from checked_of_cells (cells := group13_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, none, some w2555, none, some w152, some w11, none, none,
  none, some w2, none, none, some w6552, none, some w151, none, none, none, none, none,
  some w195, none, some w6199, none, some w6217, some w0, none, none, none, none, some w7, none,
  none, none, some w598, none, none, none, none, none, none, some w4, none, none,
  some w32213, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w6211, some w1610, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w9193, none, some w139, some w14, some w1764, none, some w290,
  some w79, some w41, none, none, some w7304, some w51, some w15, some w26757, some w7344, some w292, some w6950, some w29456,
  none, none, none, none, some w1024, some w554, some w6465, none, some w16, some w29455, none, none,
  none, none, some w73, some w22, none, none, some w2986, some w1009, none, none, none, none,
  none, some w87, some w21, none, some w1057, some w29425, none, none, none, none, none, none,
  some w96, some w23, some w7392, some w2219, none, none, none, none, none, none, none, some w115,
  some w35, some w2398, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1410, none, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14683
]
private def group13_pathWords16 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 0, 508217764225, 0, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508226535730, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 508226535715,
  0, 662589374755, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662535505765, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 653140837735, 728017028455, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9567561601, 0, 18630613553, 23211909921, 27793179185, 0, 36344996641,
  40926265905, 45507564577, 0, 0, 15642032146, 18630613554, 23211909906, 27190198578, 31764158482,
  36344996626, 41411835922, 44114084146, 0, 0, 0, 0, 23211910179, 27793179155,
  31764158483, 0, 40926265875, 44114084131, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 41390995028, 43790136916, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41391589221, 44060215141, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40821302358, 45501064278, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45501007207, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450744369, 0, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2551331397
]⟩

private def group13_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451316883991, group13_pathWords16, 3, [0, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group13_pathWords16.checked 18451316883991 = true from checked_of_cells (cells := group13_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w4842, some w2180, none, some w2228, some w11, none, none,
  none, some w2, none, none, some w2179, none, some w2227, none, none, none, none, some w3301,
  some w195, some w3560, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w30899, none, some w3881, none, none, none, none, none, none, some w4, none, none,
  some w2366, none, none, none, none, none, none, none, some w5, none, some w32217, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w26311, some w14, some w3829, some w15124, some w290,
  some w1727, some w3296, none, none, some w17, some w51, some w15, some w3828, some w5542, some w292, some w5037, some w3295,
  none, none, none, some w5240, some w1024, some w554, some w5821, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w7908, some w1555, none, none, none, none, none,
  none, some w146, some w21, none, some w6505, some w4826, none, none, none, none, none, none,
  some w159, some w23, some w6158, some w192, none, none, none, none, none, none, none, some w200,
  some w28484, some w1184, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w193, some w3964, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25251
]
private def group13_pathWords17 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 444690879025, 508226536225, 0, 662589375265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508226536210, 0,
  662589375250, 0, 0, 0, 0, 320385470995, 371390562835, 444690878995, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  508183153060, 0, 654820119460, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662533539685, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662584768630, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 19923428641, 23211909921, 27190199073, 32374018609, 36344996641,
  41398265121, 44114084641, 0, 0, 15729124674, 18630613554, 23211909906, 27190199058, 31764158514,
  36344996626, 41411835954, 44114084626, 0, 0, 0, 20024091939, 23211910179, 27793179155,
  32374018579, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36344828836, 41398265124, 0, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41408497509, 44058249061, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41408346230, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40863278439, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2557891617, 2743559457, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2756842377
]⟩

private def group13_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451323175575, group13_pathWords17, 3, [0, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group13_pathWords17.checked 18451323175575 = true from checked_of_cells (cells := group13_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, none, some w2180, none, some w2228, some w11, none, none,
  none, some w2, none, none, some w2179, none, some w2227, none, none, none, none, none,
  some w195, none, some w3082, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, none, none, none, none, none, none, some w4, some w30867, none,
  some w3089, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w32220, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w25825, some w26020, some w6445, some w14, some w3829, some w27307, some w290,
  some w28485, some w3296, none, none, some w17, some w51, some w15, some w3828, some w5542, some w292, some w5037, some w3295,
  none, none, none, some w4139, some w1024, some w554, some w6473, some w4797, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w266, some w6940, some w2220, none, none, none, none,
  none, some w87, some w21, some w5552, some w1577, some w4826, none, none, none, none, none, none,
  some w96, some w23, some w6158, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w28843, some w37,
  none, none, none, none, none, none, none, none, none, some w29443, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w24663, some w2285, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25253
]
private def group13_pathWords18 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 0, 508226536225, 0, 662589375265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508226536210, 0,
  662589375250, 0, 0, 0, 0, 0, 371390562835, 0, 517984313875,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 507363498565, 0, 654816918085, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662589019015, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10289322033, 15194150433, 20024091185, 23211909921, 27190199073, 32273356321, 36344996641,
  40863290913, 44114084641, 0, 0, 15729124674, 18630613554, 23211909906, 27190199058, 31764158514,
  36344996626, 41411835954, 44114084626, 0, 0, 0, 20024091155, 23211910179, 27793179155,
  32374019619, 36947976723, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 40926057380, 45503030868, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36341627461, 41398264389, 44058249061, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41408346230, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41411813688, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44113728393, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553954919, 2843939431,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2757108617
]⟩

private def group13_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451323177495, group13_pathWords18, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group13_pathWords18.checked 18451323177495 = true from checked_of_cells (cells := group13_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3555, none, some w2361, none, some w2228, some w11, none, none,
  none, some w2, some w3554, none, some w2360, none, some w2227, none, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w4643, none,
  some w2366, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4560, some w6089, some w2881, some w14, some w3829, some w27171, some w2983,
  some w7397, some w3296, none, none, some w17, some w2880, some w15, some w3828, some w4585, some w2982, some w5037, some w3295,
  none, none, none, none, some w1024, some w554, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, none, some w165, none, none, none, none,
  none, some w87, some w21, some w6140, some w160, some w475, none, none, none, none, none, none,
  some w5007, some w23, some w6158, some w192, none, none, none, none, none, none, none, some w5021,
  some w170, some w619, none, none, none, none, none, none, none, none, some w6504, some w37,
  none, none, none, none, none, none, none, none, none, some w6524, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4121, some w1194, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17825
]
private def group13_pathWords19 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 363621475105, 0, 517984314145, 0, 662589375265,
  728121033265, 0, 0, 0, 298089816850, 363621475090, 0, 517984314130, 0,
  662589375250, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517984097125, 0, 662533539685, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9841440305, 14621975585, 20024091425, 23211909921, 27190199073, 31734735905, 36947976993,
  40926159905, 44114084641, 0, 0, 15729124674, 20024091410, 23211909906, 27190199058, 32374019634,
  36947976978, 41411835954, 44114084626, 0, 0, 0, 0, 23211910179, 27793179155,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947759973, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32374006070, 36946650198, 41408346230, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36947759975, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41408345720, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44058240905, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557882949, 2843939397, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2753783689
]⟩

private def group13_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451323179543, group13_pathWords19, 3, [4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group13_pathWords19.checked 18451323179543 = true from checked_of_cells (cells := group13_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w2180, none, some w2228, some w11, none, none,
  none, some w2, some w136, none, some w2179, none, some w2227, none, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, none,
  some w2366, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w18194, some w3829, some w18423, some w290,
  some w18993, some w3296, none, none, some w17, some w359, some w18193, some w3828, some w18422, some w292, some w18992, some w3295,
  none, none, none, none, some w1024, some w554, none, none, some w16, some w445, none, none,
  none, none, some w73, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, some w871, some w6505, some w7430, none, none, none, none, none, none,
  some w321, some w23, some w6158, some w192, none, none, none, none, none, none, none, some w376,
  some w170, some w2000, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w5481, none,
  none, none, some w24880, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w6862
]
private def group13_pathWords20 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 508226536225, 0, 662589375265,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 508226536210, 0,
  662589375250, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 662533539685, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23163667233, 27190199073, 31753601825, 36344996641,
  41412952865, 44114084641, 0, 0, 15729124674, 18916942610, 23163667218, 27190199058, 31753601810,
  36344996626, 41412952850, 44114084626, 0, 0, 0, 0, 23211910179, 27793179155,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650213, 41408497509, 45503030373, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 41408346230, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 40853718375, 45503030375, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1416069906, 0,
  0, 0, 2588309554, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2587391557
]⟩

private def group13_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451323183639, group13_pathWords20, 3, [1, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group13_pathWords20.checked 18451323183639 = true from checked_of_cells (cells := group13_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w15507, some w30159, some w3, some w30397, some w2689, some w2180, some w2561, some w2228, some w3097, none, none,
  some w26, some w2, some w769, some w636, some w2179, some w549, some w2227, some w50, none, none, none, none,
  some w1010, some w2034, none, some w2045, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, some w814, none, none, none, none, none, some w31, none, some w6566,
  some w31850, none, none, none, none, none, none, none, some w34, none, some w2185, some w506,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w15698, none, none, none, none, none,
  none, none, none, none, none, some w15729, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w3829, some w7883, some w290,
  some w9362, some w3296, none, none, some w26021, some w51, some w15, some w3828, some w5542, some w292, some w124, some w3295,
  none, none, none, none, some w3145, some w2288, none, some w4360, some w6159, some w93, none, none,
  none, none, some w201, some w82, none, some w407, some w1766, some w1951, none, none, none, none,
  none, some w239, some w86, some w284, some w3289, some w929, none, none, none, none, none, none,
  some w232, some w90, some w774, some w679, none, none, none, none, none, none, none, some w268,
  some w657, some w1357, none, none, none, none, none, none, none, none, some w15348, some w15410,
  none, none, none, none, none, none, none, none, none, some w15411, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3515, some w3966, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17822
]
private def group13_pathWords21 : PathTable 10 := ⟨#[
  0, 169203111985, 243106408225, 298089816865, 371283499585, 435043201585, 508226536225, 591167648305, 662589375265,
  728049870145, 0, 0, 251665994770, 298089816850, 371390562610, 434886056050, 508226536210, 591146538610,
  662589375250, 728121033010, 0, 0, 0, 0, 371390562595, 435043201555, 0,
  591167648275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 728048498260, 0, 0, 0, 0, 0,
  444690800965, 0, 591163238245, 653812377445, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662371963990, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662589350200, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 705824953225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27190199073, 31764158513, 36344996641,
  41411834417, 44114084641, 0, 0, 15194150514, 18630613554, 23211909906, 27190199058, 31764158514,
  36344996626, 40926265650, 44114084626, 0, 0, 0, 0, 22726341139, 27793178915,
  0, 36947978019, 41411834387, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36946736724, 40853730900, 45503116884, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650981, 41398247749, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40854701415, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41411834424, 44114059576,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44114060169, 0, 0, 0, 0, 0, 0, 0, 0,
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
  0, 2752718729
]⟩

private def group13_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451323240975, group13_pathWords21, 3, [5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group13_pathWords21.checked 18451323240975 = true from checked_of_cells (cells := group13_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w15507, some w1, some w3, some w415, some w2689, some w2180, some w2561, some w2228, some w11, none, none,
  none, some w2, none, none, some w2179, none, some w2227, none, none, none, none, none,
  some w195, some w2034, none, some w2045, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w814, none, none, none, none, none, some w4, none, none,
  some w2366, none, none, none, none, none, none, none, some w5, none, some w2266, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w15698, none, none, none, none, none,
  none, none, none, none, none, some w15729, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w3829, some w7883, some w290,
  some w79, some w3296, none, none, some w17, some w51, some w15, some w3828, some w5542, some w292, some w5037, some w3295,
  none, none, none, none, some w3145, some w554, none, some w4360, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w407, some w1766, some w1951, none, none, none, none,
  none, some w87, some w21, some w284, some w4366, some w2127, none, none, none, none, none, none,
  some w96, some w23, some w1423, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w15348, some w15410,
  none, none, none, none, none, none, none, none, none, some w15411, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2141, none, none, some w11168, none, none, none,
  none, none, none, none, none, none, some w1386
]
private def group13_pathWords22 : PathTable 10 := ⟨#[
  0, 169203111985, 251665994785, 298089816865, 371390562865, 435043201585, 508226536225, 591167648305, 662589375265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508226536210, 0,
  662589375250, 0, 0, 0, 0, 0, 371390562835, 435043201555, 0,
  591167648275, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 728048498260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662533539685, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654748918870, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662589350200, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 705824953225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27190199073, 31764158513, 36344996641,
  40926265905, 44114084641, 0, 0, 15729124674, 18630613554, 23211909906, 27190199058, 31764158514,
  36344996626, 41411835954, 44114084626, 0, 0, 0, 0, 22726341139, 27793179155,
  0, 36947978019, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946736724, 40853730900, 45503116884, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 40921807429, 45503031141, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41398248534, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41411834424, 44114059576,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44114060169, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736643141, 0, 0, 2587390533, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2553357398
]⟩

private def group13_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451323240983, group13_pathWords22, 3, [4, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group13_pathWords22.checked 18451323240983 = true from checked_of_cells (cells := group13_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w30403, some w1927, some w2180, some w1752, some w2228, some w750, none, none,
  none, some w2, none, some w1926, some w2179, some w1751, some w2227, none, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w2265,
  some w2366, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w2250, some w3829, some w7883, some w290,
  some w3167, some w3296, none, none, some w17, some w51, some w2331, some w3828, some w5542, some w292, some w3290, some w3295,
  none, none, none, none, some w1024, some w554, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, some w6935, some w5853, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w11067, some w149, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2141
]
private def group13_pathWords23 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371305587745, 435043201825, 508226536225, 591167648545, 662589375265,
  728055043105, 0, 0, 0, 298089816850, 0, 435043201810, 508226536210, 591167648530,
  662589375250, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591164159845, 662533539685, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 22726341409, 27190199073, 31764158513, 36344996641,
  41411834657, 44114084641, 0, 0, 15729124674, 18630613554, 22726341394, 27190199058, 31764158514,
  36344996626, 41411834642, 44114084626, 0, 0, 0, 0, 23211910179, 27793179155,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947769189, 41408345957, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1420395297, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736643141
]⟩

private def group13_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451323306519, group13_pathWords23, 3, [0, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group13_pathWords23.checked 18451323306519 = true from checked_of_cells (cells := group13_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w30413, some w84, some w2180, none, some w2228, some w11, none, none,
  none, some w2, some w30412, some w83, some w2179, none, some w2227, none, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  some w2366, some w568, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w202, some w3829, some w7883, some w290,
  some w79, some w3296, none, none, some w17, some w51, some w203, some w3828, some w5542, some w292, some w5037, some w3295,
  none, none, none, none, some w1024, some w554, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, some w1066, some w2392, some w5874, none, none, none, none, none, none,
  some w96, some w23, some w6158, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w11067, none, none, none, none, some w3818, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1194
]
private def group13_pathWords24 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371324453665, 434991899425, 508226536225, 0, 662589375265,
  728121033265, 0, 0, 0, 298089816850, 371324453650, 434991899410, 508226536210, 0,
  662589375250, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 662533539685, 728048486245, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 22675039009, 27190199073, 31764158513, 36344996641,
  40926265905, 44114084641, 0, 0, 15729124674, 18630613554, 22675038994, 27190199058, 31764158514,
  36344996626, 41411835954, 44114084626, 0, 0, 0, 0, 23211910179, 27793179155,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 40853718885, 45503104869, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41408346230, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1420395297, 0, 0,
  0, 0, 2844213809, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2843939397
]⟩

private def group13_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451323437591, group13_pathWords24, 3, [0, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group13_pathWords24.checked 18451323437591 = true from checked_of_cells (cells := group13_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w30673, some w2180, none, some w2228, some w11, none, none,
  none, some w2, none, some w30672, some w2179, none, some w2227, none, none, none, none, none,
  some w195, some w2552, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  some w2366, none, none, none, none, none, none, none, some w5, some w185, some w32211, some w1474,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w3829, some w27123, some w290,
  some w28850, some w3296, none, none, some w17, some w273, some w15, some w3828, some w27122, some w292, some w28849, some w3295,
  none, none, none, none, some w5526, some w554, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, none, some w6505, some w4826, none, none, none, none, none, none,
  some w96, some w23, some w28834, some w192, none, none, none, none, none, none, none, some w286,
  some w170, some w1486, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4312, none, none, none, some w25270, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1308
]
private def group13_pathWords25 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 443802026785, 508226536225, 0, 662589375265,
  728121033265, 0, 0, 0, 298089816850, 0, 443802026770, 508226536210, 0,
  662589375250, 0, 0, 0, 0, 0, 371390562835, 435815072275, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662533539685, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662533539670, 728048485750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27190199073, 31485166369, 36344996641,
  41411904289, 44114084641, 0, 0, 15729124674, 18648507154, 23211909906, 27190199058, 31485166354,
  36344996626, 41411904274, 44114084626, 0, 0, 0, 0, 23498211859, 27793179155,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41408497509, 44058249061, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41408497494, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 40853718375, 45503030359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1733600033, 0,
  0, 0, 2757198625, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2843944022
]⟩

private def group13_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451323699735, group13_pathWords25, 3, [0, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group13_pathWords25.checked 18451323699735 = true from checked_of_cells (cells := group13_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, none, some w2180, none, some w2228, some w11, none, none,
  none, some w2, none, none, some w2179, none, some w2227, none, none, none, none, none,
  some w195, none, some w4024, none, some w3725, some w0, none, none, none, none, some w7, none,
  none, none, some w62, none, none, none, none, none, none, some w4, none, none,
  some w2366, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w3879, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w5516, some w4766, some w139, some w14, some w3829, some w27208, some w290,
  some w5036, some w3296, none, none, some w17, some w51, some w15, some w3828, some w5542, some w292, some w5037, some w3295,
  none, none, none, none, some w1024, some w554, some w6120, none, some w16, some w5044, none, none,
  none, none, some w73, some w22, none, none, some w584, some w326, none, none, none, none,
  none, some w87, some w21, none, some w282, some w4826, none, none, none, none, none, none,
  some w96, some w23, some w5564, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1814, none, none, some w11198, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group13_pathWords26 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 0, 508226536225, 0, 662589375265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508226536210, 0,
  662589375250, 0, 0, 0, 0, 0, 371390562835, 0, 508226535955,
  0, 662589374995, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662533539685, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 653392495975, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10861496881, 15642032161, 18630613553, 23211909921, 27190199073, 31764133921, 36344996641,
  41411835937, 44114084641, 0, 0, 15729124674, 18630613554, 23211909906, 27190199058, 31764158514,
  36344996626, 41411835954, 44114084626, 0, 0, 0, 0, 23211910179, 27793179155,
  31764158499, 0, 40926265875, 44114084371, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41390606181, 44058249061, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40837030998, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985258273,
  0, 0, 2757130273, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group13_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451327369751, group13_pathWords26, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group13_pathWords26.checked 18451327369751 = true from checked_of_cells (cells := group13_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w4842, some w132, none, some w152, some w11, none, none,
  none, some w2, none, none, some w131, none, some w151, none, none, none, none, some w3301,
  some w195, some w3560, none, none, some w32229, some w0, none, none, none, none, some w7, some w109,
  some w3186, none, some w3439, none, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, some w3198, none,
  none, none, none, none, none, none, none, some w6, some w31861, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w26050, none, some w2805, some w245, none, none,
  some w28855, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1024, some w554, none, none, some w16, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w26858, none, none, some w1484, none, none, none, none, none, none, none,
  none, none, some w28506, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17233, none,
  some w1702, some w17375, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w9982, some w17374, none, none,
  some w6410, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w23891, none, none, some w24681, none, none, none,
  none, none, none, none, none, none, some w24682
]
private def group13_pathWords27 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 444690879025, 508224447265, 0, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  654820287250, 0, 0, 0, 0, 320385470995, 371390562835, 444690878995, 0,
  0, 662640677395, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  508183161220, 0, 662249498500, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249490550, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 654079763815, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15645238561, 0, 23211582241, 27188110113, 0, 0,
  41415042337, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 23211910179, 27793179155,
  0, 0, 40926265875, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27787931941, 0, 0, 41391785829, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 40879985238, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983057697, 0, 1418306337, 1736745761, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1450721811,
  1736725011, 0, 0, 2557891091, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736745765, 0, 0, 2554999077, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2554999382
]⟩

private def group13_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451331564183, group13_pathWords27, 2, [0, 2, 4, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group13_pathWords27.checked 18451331564183 = true from checked_of_cells (cells := group13_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, none, some w132, none, some w152, some w11, none, none,
  none, some w2, none, none, some w131, none, some w151, none, none, none, none, none,
  some w195, none, some w3082, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, none, none, none, none, none, none, some w4, some w2455, none,
  some w2226, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w2464, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w2966, some w3386, some w6445, some w2805, some w245, some w5262, some w290,
  some w79, some w41, none, none, some w17, some w51, some w2884, some w258, some w708, some w292, some w1201, none,
  none, none, none, some w4139, some w1024, some w554, some w6473, some w4797, some w16, some w3298, none, none,
  none, none, some w73, some w22, some w582, some w266, some w4609, none, none, none, none, none,
  none, some w87, some w21, some w5552, some w5850, some w4820, none, none, none, none, none, none,
  some w96, some w23, some w882, none, none, none, none, none, none, none, none, some w115,
  some w28507, some w7970, none, none, none, none, none, none, none, none, some w3165, some w37,
  none, none, none, none, none, none, none, none, none, some w3171, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24223, some w24683, none, none, none, none, none, none, none,
  none, none, some w14712
]
private def group13_pathWords28 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 0, 508224447265, 0, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 517984313875,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 507363629125, 0, 662249568325, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249559175, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10289191473, 15728924193, 20024091185, 23211582241, 27188110113, 32374019617, 36344996641,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211582226, 27188110098, 31764027954,
  36344996626, 40926267954, 0, 0, 0, 0, 20024091155, 23211910179, 27793179155,
  32374019619, 36947976723, 40926265875, 45504356883, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 41390598020, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36341627461, 41391913029, 43774277701, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590070, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40879985255, 43774268551, 0,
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
  0, 0, 0, 0, 0, 0, 2225279591, 2554999399, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586993992
]⟩

private def group13_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451331566103, group13_pathWords28, 3, [6, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group13_pathWords28.checked 18451331566103 = true from checked_of_cells (cells := group13_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3555, none, some w2361, none, some w152, some w11, none, none,
  none, some w2, some w3554, none, some w2360, none, some w151, none, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w4643, none,
  some w196, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4560, some w6089, some w2881, some w2805, some w245, some w4150, some w2983,
  some w28854, some w1750, none, none, some w17, some w2880, some w2884, some w258, some w4585, some w2982, some w28853, some w1749,
  none, none, none, none, some w1024, some w554, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, none, some w165, none, none, none, none,
  none, some w87, some w21, some w6140, some w160, some w475, none, none, none, none, none, none,
  some w5007, some w23, some w882, none, none, none, none, none, none, none, none, some w5021,
  some w35, some w1796, none, none, none, none, none, none, none, none, some w6504, some w37,
  none, none, none, none, none, none, none, none, none, some w6524, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3952, none, none, none, none, some w25282, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12726
]
private def group13_pathWords29 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 363621475105, 0, 517984314145, 0, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 363621475090, 0, 517984314130, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517984097125, 0, 662249441125, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9841440305, 14621975585, 20024091425, 23211582241, 27188110113, 31736824865, 36947976993,
  41415041825, 45504357153, 0, 0, 15729124674, 20024091410, 23211582226, 27188110098, 32374019634,
  36947976978, 41415041810, 45504357138, 0, 0, 0, 0, 23211910179, 27793179155,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947759973, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32374006070, 36946650198, 41390590070, 0, 0, 0,
  0, 0, 0, 0, 0, 36947759975, 41390589287, 45504140135, 0,
  0, 0, 0, 0, 0, 0, 0, 41408345720, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44058240905, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1418158881, 0, 0,
  0, 0, 2760336161, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844009317
]⟩

private def group13_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451331568151, group13_pathWords29, 3, [0, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group13_pathWords29.checked 18451331568151 = true from checked_of_cells (cells := group13_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w132, none, some w152, some w11, none, none,
  none, some w2, some w136, none, some w131, none, some w151, none, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, none,
  some w196, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w2805, some w245, some w2670, some w290,
  some w4605, some w41, none, none, some w17, some w359, some w2884, some w258, some w2669, some w292, some w4604, none,
  none, none, none, none, some w1024, some w554, none, none, some w16, some w445, none, none,
  none, none, some w73, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, some w871, some w1484, some w734, none, none, none, none, none, none,
  some w321, some w23, some w882, none, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1702, none, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w7279
]
private def group13_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 508224447265, 0, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 508224447250, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211582241, 27188110113, 31751512865, 36344996641,
  40926225185, 45507564577, 0, 0, 15729124674, 18916942610, 23211582226, 27188110098, 31751512850,
  36344996626, 40926225170, 0, 0, 0, 0, 0, 23211910179, 27793179155,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650213, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 41390590070, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1418306337, 0, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2586911845
]⟩

private def group13_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451331572247, group13_pathWords30, 3, [0, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group13_pathWords30.checked 18451331572247 = true from checked_of_cells (cells := group13_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w1489, some w1, some w3, some w415, some w2689, some w132, some w2561, some w152, some w11, none, none,
  none, some w2, none, none, some w131, none, some w151, none, none, none, none, none,
  some w195, some w2034, none, some w2045, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, none, none, none, none, none, none, some w4, none, none,
  some w19748, none, none, none, none, none, none, none, some w5, none, some w1513, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w1494, none, none, none, none, none,
  none, none, none, none, none, some w1562, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w2805, some w245, some w1344, some w290,
  some w79, some w41, none, none, some w17, some w51, some w2884, some w258, some w708, some w292, some w1201, none,
  none, none, none, none, some w3145, some w554, none, some w4360, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w407, some w343, none, none, none, none, none,
  none, some w87, some w21, some w18557, some w2080, some w734, none, none, none, none, none, none,
  some w96, some w23, some w5571, some w3547, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w2395, some w1794,
  none, none, none, none, none, none, none, none, none, some w2027, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w14547, none, none, some w11165, none, none, none,
  none, none, none, none, none, none, some w612
]
private def group13_pathWords31 : PathTable 10 := ⟨#[
  0, 169202981425, 251665994785, 298089816865, 371390562865, 435043201585, 508224447265, 591167648305, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 435043201555, 0,
  591167648275, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654079764325, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249636950, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249629000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700389414025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211582241, 27188110113, 31764027953, 36344996641,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211582226, 27188110098, 31764027954,
  36344996626, 40926267954, 0, 0, 0, 0, 0, 22726341139, 27793179155,
  0, 36947978019, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 35604473701, 41390602309, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391981654, 43774346326, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391973704, 43774338376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43796288649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1730230853, 0, 0, 2586998853, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830
]⟩

private def group13_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451331629591, group13_pathWords31, 3, [4, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group13_pathWords31.checked 18451331629591 = true from checked_of_cells (cells := group13_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w2306, some w1927, some w132, some w1752, some w152, some w1516, none, none,
  none, some w2, none, some w1926, some w131, some w1751, some w151, some w1515, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w2265,
  some w196, some w1937, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w2250, some w245, some w1344, some w290,
  some w2023, some w41, none, none, some w17, some w51, some w2331, some w258, some w708, some w292, some w2298, some w5876,
  none, none, none, none, some w1024, some w554, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, some w6935, some w3408, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1702, none, none, none, some w24882, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2068
]
private def group13_pathWords32 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371307676705, 435043201825, 508224447265, 591167648545, 654820287265,
  728069731105, 0, 0, 0, 298089816850, 0, 435043201810, 508224447250, 591167648530,
  654820287250, 728069731090, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591164159845, 662249441125, 728066242405, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 22726341409, 27188110113, 31764027953, 36344996641,
  40874963745, 45507564577, 0, 0, 15729124674, 18630613554, 22726341394, 27188110098, 31764027954,
  36344996626, 40874963730, 45504358194, 0, 0, 0, 0, 23211910179, 27793179155,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947769189, 40871475045, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1418306337, 0, 0,
  0, 2588439329, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557678149
]⟩

private def group13_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451331695127, group13_pathWords32, 3, [0, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group13_pathWords32.checked 18451331695127 = true from checked_of_cells (cells := group13_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1301, some w84, some w132, none, some w152, some w11, none, none,
  none, some w2, some w1300, some w83, some w131, none, some w151, none, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  some w196, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w2805, some w245, some w1344, some w290,
  some w79, some w41, none, none, some w17, some w51, some w2884, some w258, some w708, some w292, some w1201, none,
  none, none, none, none, some w1024, some w554, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, some w1066, some w896, some w734, none, none, none, none, none, none,
  some w96, some w23, some w882, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5207, none, none, none, some w7805, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w8436
]
private def group13_pathWords33 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371322364705, 434991899425, 508224447265, 0, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 371322364690, 434991899410, 508224447250, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211582241, 27188110113, 31764027953, 36344996641,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211582226, 27188110098, 31764027954,
  36344996626, 40926267954, 0, 0, 0, 0, 0, 23211910179, 27793179155,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 41390589797, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590070, 0, 0, 0,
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

private def group13_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451331826199, group13_pathWords33, 3, [0, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group13_pathWords33.checked 18451331826199 = true from checked_of_cells (cells := group13_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w1591, some w132, none, some w152, some w11, none, none,
  none, some w2, none, some w1590, some w131, none, some w151, none, none, none, none, none,
  some w195, some w2552, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, some w185, some w1986, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w2805, some w26763, some w2750, some w290,
  some w4602, some w41, none, none, some w17, some w273, some w2884, some w26762, some w3158, some w292, some w5030, none,
  none, none, none, none, some w5526, some w554, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, none, some w1484, some w734, none, none, none, none, none, none,
  some w96, some w23, some w6156, some w5857, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4312, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612
]
private def group13_pathWords34 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 443799937825, 508224447265, 0, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 443799937810, 508224447250, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 435815072275, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249441110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211582241, 27238114081, 31483077409, 36344996641,
  40925176609, 45507564577, 0, 0, 15729124674, 18648507154, 23211582226, 27238114066, 31483077394,
  36344996626, 40925176594, 0, 0, 0, 0, 0, 23498211859, 27793179155,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391785814, 43774150486, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1733600033, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830
]⟩

private def group13_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451332088343, group13_pathWords34, 3, [0, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group13_pathWords34.checked 18451332088343 = true from checked_of_cells (cells := group13_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, none, some w132, none, some w152, some w11, none, none,
  none, some w2, none, none, some w131, none, some w151, none, none, none, none, none,
  some w195, none, some w4024, none, some w3725, some w0, none, none, none, none, some w7, none,
  none, none, some w62, none, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w1163, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w5516, some w4766, some w139, some w2805, some w245, some w5541, some w290,
  some w5036, some w41, none, none, some w17, some w51, some w2884, some w258, some w708, some w292, some w1201, none,
  none, none, none, none, some w1024, some w554, some w6120, none, some w16, some w5044, none, none,
  none, none, some w73, some w22, none, none, some w584, some w326, none, none, none, none,
  none, some w87, some w21, none, some w282, some w734, none, none, none, none, none, none,
  some w96, some w23, some w1623, none, none, none, none, none, none, none, none, some w115,
  some w35, some w4379, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1814, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group13_pathWords35 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 0, 508224447265, 0, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 508226535955,
  0, 662589374995, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249686375, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10861496881, 15642032161, 18630613553, 23211582241, 27188110113, 31764158497, 36344996641,
  41411835937, 45507564577, 0, 0, 15729124674, 18630613554, 23211582226, 27188110098, 31764027954,
  36344996626, 40926267954, 0, 0, 0, 0, 0, 23211910179, 27793179155,
  31764158499, 0, 40926265875, 44114084371, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41390606181, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390605398, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774395751, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985258273,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group13_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451335758359, group13_pathWords35, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group13_pathWords35.checked 18451335758359 = true from checked_of_cells (cells := group13_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w4842, some w3870, none, some w152, some w11, none, none,
  none, some w2, none, none, none, none, some w151, none, none, none, none, some w3301,
  some w195, some w3560, some w2511, none, none, some w0, none, none, none, none, some w7, some w109,
  some w112, none, some w3881, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w213, some w5239, none, some w3059, some w275, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5240, none, some w3391, some w5821, none, none, none, none, none,
  none, none, none, some w406, some w956, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w159, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4746, some w1008,
  none, some w1411, some w1814, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w23616, none, some w7781, some w6852, none,
  none, none, none, none, none, none, none, some w3953, some w515, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1865
]
private def group13_pathWords36 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 444690879025, 508292645425, 0, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  654820287250, 0, 0, 0, 0, 320385470995, 371390562835, 444690878995, 508292645395,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  508292641060, 0, 654820119460, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124641, 20024091937, 0, 27788616481, 31768290081, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 20024091939, 0, 27256308243,
  32374018579, 0, 0, 0, 0, 0, 0, 0, 0,
  27256303908, 31768290084, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983061537, 1166648097, 0, 1703519009, 1985258273,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1251496467, 0,
  1736786451, 2023375379, 0, 0, 0, 0, 0, 0, 0,
  0, 1703519012, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371350
]⟩

private def group13_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451348341399, group13_pathWords36, 2, [0, 2, 3, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group13_pathWords36.checked 18451348341399 = true from checked_of_cells (cells := group13_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w1488, some w1, some w1235, some w415, some w1262, some w3870, none, some w152, some w11, none, none,
  none, some w1234, none, some w1261, none, none, some w151, none, none, none, none, none,
  some w195, none, some w2511, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, some w67, none, none, none, none, none, some w1471, none, none,
  none, none, none, none, none, none, none, none, some w1492, none, some w11752, none,
  none, none, none, none, none, none, none, some w1493, none, none, none, none,
  none, none, none, none, none, none, some w1530, none, none, none, none, none,
  none, none, none, none, none, some w1563, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3524, some w14, some w3059, some w1976, some w290,
  some w79, some w141, none, none, some w17, some w2249, some w15, some w3151, some w1975, some w292, some w1201, some w142,
  none, none, none, none, some w1024, some w3391, some w6915, none, some w16, some w92, none, none,
  none, none, some w73, some w406, some w956, none, some w162, some w365, none, none, none, none,
  none, some w3529, some w2445, none, none, none, none, none, none, none, none, none,
  some w3533, some w2602, some w13147, some w11588, none, none, none, none, none, none, none, some w4167,
  some w2345, none, none, none, none, none, none, none, none, none, some w4376, some w2347,
  none, none, none, none, none, none, none, none, none, some w4621, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3052,
  none, none, some w1615, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6415
]
private def group13_pathWords37 : PathTable 10 := ⟨#[
  0, 157463045425, 251665994785, 320385471265, 371390562865, 444690879265, 508292645425, 0, 654820287265,
  728121033265, 0, 0, 0, 320385471250, 0, 444690879250, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 508292645395,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690866485, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517984097110, 0, 662533527670, 0, 0, 0, 0,
  0, 0, 0, 0, 591164159335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662533527160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 704931784585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 20024091953, 23211909921, 27788616481, 32374018849, 36344996641,
  40926265905, 45507564321, 0, 0, 15729124674, 20024091954, 23211909906, 27788616466, 32374018834,
  36344996626, 40926267954, 45507564306, 0, 0, 0, 0, 23211910179, 27256308243,
  31768290339, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 0, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793179189, 32374006069, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32374006614, 36947759958, 41408485494, 44058237046, 0, 0,
  0, 0, 0, 0, 0, 36947768679, 41408345447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41408484984, 44058236536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44060469129, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1703518994,
  0, 0, 2557891346, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2588021590
]⟩

private def group13_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451348341527, group13_pathWords37, 3, [1, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group13_pathWords37.checked 18451348341527 = true from checked_of_cells (cells := group13_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, none, some w3870, none, some w152, some w11, none, none,
  none, some w2, none, none, none, none, some w151, none, none, none, none, none,
  some w195, none, some w2511, none, some w32226, some w0, none, none, none, none, some w7, none,
  some w112, none, some w757, none, none, none, none, none, none, some w4, none, none,
  some w3089, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w31867, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w25830, some w26046, some w26327, some w14, some w3059, some w275, some w290,
  some w28851, some w41, none, none, some w17, some w51, some w15, some w3151, some w289, some w292, some w1201, none,
  none, none, none, some w26326, some w1024, some w3391, some w6915, some w4797, some w16, some w29467, none, none,
  none, none, some w73, some w406, some w956, some w266, some w6946, some w6511, none, none, none, none,
  none, some w87, some w21, some w5552, some w6492, none, none, none, none, none, none, none,
  some w27318, some w23, some w28512, some w1069, none, none, none, none, none, none, none, some w27589,
  some w28513, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230, some w1307, none, none, none, none, none, none, none,
  none, none, some w3811
]
private def group13_pathWords38 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 0, 508292645425, 0, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 508292645395,
  0, 662591463955, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 662249568340, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654816918085, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 654255002215, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10326723121, 15642162721, 20023960113, 23211909921, 27788616481, 31768290081, 36344996641,
  41411966497, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27788616466, 31768290066,
  36344996626, 40926267954, 0, 0, 0, 0, 20023960083, 23211910179, 27256308243,
  31768290339, 36947976723, 40926265875, 44116173331, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 36946650708, 41391913044, 43774277716, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36341627461, 40926067269, 0, 0, 0, 0,
  0, 0, 0, 32301003046, 36946650198, 40890937638, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 35779711591, 40890937959, 0, 0,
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
  0, 0, 0, 0, 0, 0, 2309165671, 2586985831, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911832
]⟩

private def group13_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451348343319, group13_pathWords38, 3, [6, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group13_pathWords38.checked 18451348343319 = true from checked_of_cells (cells := group13_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3555, none, some w2361, none, some w19824, some w11, none, none,
  none, some w2, some w3554, none, some w2360, none, some w19823, none, none, none, none, none,
  some w195, none, some w2511, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, none, none, none, none, none, none, some w4, some w4643, none,
  some w32206, some w18, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w32205, some w309, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14, none, some w275, none,
  some w28517, some w19141, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w21, none, some w160, some w475, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2393, some w4183, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w29418, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w23778, none, some w1814, none, some w7810, some w2962, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1139, none, some w4121, some w25246, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w14719, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group13_pathWords39 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 363621475105, 0, 517984314145, 0, 662591464225,
  728121033265, 0, 0, 0, 298089816850, 363621475090, 0, 517984314130, 0,
  662591464210, 0, 0, 0, 0, 0, 371390562835, 0, 508292645395,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517984097125, 0, 662533531525, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662533531015, 728085173095, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 23211909921, 0, 31768290081, 0,
  40892605473, 44116173601, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373936709, 0, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40890405735, 45505323879, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44058240393, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1486504497, 0, 1985258273,
  0, 2588238625, 2844091169, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333, 0, 2557882949, 2753783685, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2588021607, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group13_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451348345367, group13_pathWords39, 2, [0, 4, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group13_pathWords39.checked 18451348345367 = true from checked_of_cells (cells := group13_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w65, some w30122, some w3, none, some w2689, none, some w2561, some w152, none, none, none,
  some w26, some w2, some w769, some w636, some w8684, some w549, some w151, some w50, none, none, none, some w19373,
  some w1010, some w2034, some w11688, some w2045, some w31871, some w56, none, none, none, none, some w27, some w2259,
  some w699, some w97, some w19749, some w5102, none, none, none, none, none, some w31, none, some w6566,
  none, none, none, none, none, none, none, none, some w34, none, some w2266, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w32202, none, none, none, none, none,
  none, none, none, none, none, some w32637, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w18164, none, some w18298, none, none, none, some w2682, none, none,
  none, none, none, some w986, none, none, none, some w5299, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w943, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14506, none, some w23849, none, none,
  none, some w25254, none, none, none, none, none, some w6392, none, none, none, some w3054,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w8441
]
private def group13_pathWords40 : PathTable 10 := ⟨#[
  0, 153168078145, 216733882945, 298089816865, 0, 435043201585, 0, 591167648305, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 434886056050, 508292645170, 591146538610,
  654820287250, 728121033010, 0, 0, 0, 320383382035, 371390562595, 435043201555, 508292645155,
  591167648275, 654285345955, 728121032995, 0, 0, 0, 0, 371390558740, 442939119700,
  508292641300, 591146415700, 654285345700, 728087601940, 0, 0, 0, 0, 0,
  444690800965, 0, 591163238245, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654748918870, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662518789720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 704695985545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 20023961379, 0, 27256308003,
  0, 0, 0, 45505475091, 0, 0, 0, 0, 0,
  27256304148, 0, 0, 0, 45505475092, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1251504659, 0,
  1703519251, 0, 0, 0, 2757128723, 0, 0, 0, 0,
  0, 1703355156, 0, 0, 0, 2844205844, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2735896662
]⟩

private def group13_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451348406799, group13_pathWords40, 2, [2, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group13_pathWords40.checked 18451348406799 = true from checked_of_cells (cells := group13_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w2689, some w3870, some w2561, some w152, some w11, none, none,
  none, some w2, none, none, none, none, some w151, none, none, none, none, some w19373,
  some w195, some w2034, some w2511, some w2045, none, some w0, none, none, none, none, some w7, some w2259,
  some w112, some w97, some w19749, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w2266, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3141, some w26328, none, none, some w275, some w290,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w18164, none, none, some w6915, some w4360, none, none, none, none,
  none, none, none, none, some w956, some w407, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w115,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4746, some w1008,
  none, none, some w1814, some w751, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14506, none, none, some w6852, some w1223,
  none, none, none, none, none, none, none, none, some w515, some w24231, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24228
]
private def group13_pathWords41 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 435043201585, 508292645425, 591167648305, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  654820287250, 0, 0, 0, 0, 320383382035, 371390562835, 435043201555, 508292645395,
  591167648275, 0, 728121033235, 0, 0, 0, 0, 371390558500, 442939119700,
  508292641060, 591146415700, 654285345700, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654748918870, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15728994081, 20023961377, 0, 0, 31768290081, 36344996641,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 20023961379, 0, 0,
  31768290339, 36947978019, 0, 0, 0, 0, 0, 0, 0,
  0, 31768290084, 36946736724, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983061537, 1166648097, 0, 0, 1985258273,
  2271560241, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1251504659, 0,
  0, 2023375379, 2271560211, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 2238129060, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2236231975
]⟩

private def group13_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451348406807, group13_pathWords41, 2, [0, 2, 3, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group13_pathWords41.checked 18451348406807 = true from checked_of_cells (cells := group13_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w30082, some w1, some w19375, some w415, some w1927, some w3870, some w1752, some w152, some w11, none, none,
  none, some w19374, none, some w1926, none, some w1751, some w151, none, none, none, none, none,
  some w195, none, some w2511, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, some w1220, none, none, none, none, none, some w4, none, some w2265,
  none, none, none, none, none, none, none, none, some w5, none, some w32208, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w32207, none, none, none, none, none,
  none, none, none, none, none, some w32645, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w26329, some w2250, some w3059, some w275, some w290,
  some w3167, some w2153, none, none, some w17, some w18165, some w2331, some w3151, some w289, some w292, some w3290, some w2173,
  none, none, none, none, some w1024, some w3391, some w6915, none, some w16, some w92, none, none,
  none, none, some w73, some w406, some w956, none, some w2679, some w3690, none, none, none, none,
  none, some w87, some w21, some w6935, some w5853, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, some w2606, none, none, none, none, none, none, none, none, some w28833, some w29420,
  none, none, none, none, none, none, none, none, none, some w29429, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612, some w25248, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group13_pathWords42 : PathTable 10 := ⟨#[
  0, 157462914865, 251665994785, 320383382305, 371390562865, 435043201825, 508292645425, 591167648545, 654820287265,
  728121033265, 0, 0, 0, 320383382290, 0, 435043201810, 0, 591167648530,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 508292645395,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 728087605540, 0, 0, 0, 0, 0,
  444690797125, 0, 591164159845, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662533535830, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662533535320, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 704931915145,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 20023961393, 22726341409, 27788616481, 31768290081, 36344996641,
  41411834657, 45505475361, 0, 0, 15729124674, 20023961394, 22726341394, 27788616466, 31768290066,
  36344996626, 41411834642, 45505475346, 0, 0, 0, 0, 23211910179, 27256308243,
  31768290339, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 0, 40892838180, 45505475364, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947769189, 41408345957, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45505323319, 0,
  0, 0, 0, 0, 0, 0, 0, 41408493144, 44058244696,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44060599689, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830, 2753787990, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group13_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451348472343, group13_pathWords42, 3, [5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group13_pathWords42.checked 18451348472343 = true from checked_of_cells (cells := group13_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w30677, some w3870, none, some w152, some w11, none, none,
  none, some w2, none, none, none, none, some w151, none, none, none, none, none,
  some w195, some w30676, some w2511, none, none, some w0, none, none, none, none, some w7, some w1378,
  some w112, none, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w129, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w3059, some w275, some w290,
  some w4602, some w41, none, none, some w17, some w273, some w15, some w3151, some w289, some w292, some w5030, none,
  none, none, none, none, some w5526, some w3391, some w27136, none, some w16, some w333, none, none,
  none, none, some w432, some w406, some w2538, none, none, none, none, none, none, none,
  none, some w87, some w21, none, none, none, none, none, none, none, none, none,
  some w96, some w23, some w1250, some w1069, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4312, none, none, some w7803, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612
]
private def group13_pathWords43 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 443868135985, 508292645425, 0, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 443868135955, 508292645395,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 443868131620,
  508292641060, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27788616481, 31768290081, 36344996641,
  40925176609, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27788616466, 31768290066,
  36344996626, 40925176594, 0, 0, 0, 0, 0, 23498211859, 27256308243,
  31551275539, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27256303908, 31551271204, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390589302, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1733600033, 0,
  0, 2555683617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830
]⟩

private def group13_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451348865559, group13_pathWords43, 3, [0, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group13_pathWords43.checked 18451348865559 = true from checked_of_cells (cells := group13_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, none, some w3870, none, some w152, some w11, none, none,
  none, some w2, none, none, none, none, some w151, none, none, none, none, none,
  some w195, none, some w2511, none, some w3725, some w0, none, none, none, none, some w7, none,
  some w112, none, some w62, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w3879, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w5516, some w4766, some w139, some w14, some w3059, some w275, some w290,
  some w5036, some w41, none, none, some w17, some w51, some w15, some w3151, some w289, some w292, some w1201, none,
  none, none, none, none, some w1024, some w3391, some w6915, none, some w16, some w5044, none, none,
  none, none, some w73, some w406, some w956, none, some w584, some w326, none, none, none, none,
  none, some w87, some w21, none, some w282, none, none, none, none, none, none, none,
  some w96, some w23, some w5564, some w1069, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w17443, none, some w612, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group13_pathWords44 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 0, 508292645425, 0, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 508292645395,
  0, 662589374995, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 653392495975, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10861496881, 15642032161, 18630613553, 23211909921, 27788616481, 31768290081, 36344996641,
  41411835937, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27788616466, 31768290066,
  36344996626, 40926267954, 0, 0, 0, 0, 0, 23211910179, 27256308243,
  31768290339, 0, 40926265875, 44114084371, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40837030998, 43774138486, 0, 0,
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
  0, 0, 0, 0, 2015601750, 0, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group13_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451352535575, group13_pathWords44, 3, [5, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group13_pathWords44.checked 18451352535575 = true from checked_of_cells (cells := group13_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, none, some w2180, none, some w2228, some w11, none, none,
  none, some w2, none, none, some w2179, none, some w2227, none, none, none, none, none,
  some w195, none, some w2511, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, none, none, none, none, none, none, some w4, none, none,
  some w2366, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w32210, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w3829, some w275, some w290,
  some w79, some w3296, none, none, some w17, some w51, some w15, some w3828, some w289, some w292, some w5037, some w3295,
  none, none, none, none, some w1024, some w3391, some w6915, none, some w16, some w92, none, none,
  none, none, some w73, some w406, some w956, none, none, none, none, none, none, none,
  none, some w87, some w21, none, some w6505, some w4826, none, none, none, none, none, none,
  some w96, some w23, some w28830, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1814, none, none, some w3267, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group13_pathWords45 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 0, 508226536225, 0, 662589375265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508226536210, 0,
  662589375250, 0, 0, 0, 0, 0, 371390562835, 0, 508292645395,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662533539685, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662533539175, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27190199073, 31768290081, 36344996641,
  40926265905, 44114084641, 0, 0, 15729124674, 18630613554, 23211909906, 27190199058, 31768290066,
  36344996626, 41411835954, 44114084626, 0, 0, 0, 0, 23211910179, 27256308243,
  31768290339, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41408497509, 44058249061, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41408346198, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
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

private def group13_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451356729879, group13_pathWords45, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group13_pathWords45.checked 18451356729879 = true from checked_of_cells (cells := group13_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, none, some w132, none, some w152, some w11, none, none,
  none, some w2, none, none, some w131, none, some w151, none, none, none, none, none,
  some w195, none, some w2511, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, none, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w2617, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w2805, some w3059, some w12910, some w290,
  some w79, some w41, none, none, some w17, some w51, some w2884, some w3151, some w12909, some w292, some w1201, none,
  none, none, none, none, some w1024, some w3391, some w6915, none, some w16, some w92, none, none,
  none, none, some w73, some w406, some w956, none, none, none, none, none, none, none,
  none, some w87, some w21, none, some w1484, some w734, none, none, none, none, none, none,
  some w96, some w23, some w4608, some w1069, none, none, none, none, none, none, none, some w115,
  some w35, some w7413, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1814, none, some w7803, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group13_pathWords46 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 0, 508224447265, 0, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 508292645395,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249440615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211582241, 27788616481, 31767962401, 36344996641,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211582226, 27788616466, 31767962386,
  36344996626, 40926267954, 0, 0, 0, 0, 0, 23211910179, 27256308243,
  31768290339, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590038, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774149991, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985258273,
  0, 2555683617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group13_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451365118487, group13_pathWords46, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group13_pathWords46.checked 18451365118487 = true from checked_of_cells (cells := group13_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w4842, some w30977, none, some w152, some w11, none, none,
  none, some w2, none, none, none, none, some w151, none, none, none, none, some w3301,
  some w195, some w3560, some w30976, none, none, some w0, none, none, none, none, some w7, some w109,
  some w1698, none, some w3881, none, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w26330, some w4991, some w554, some w5255, none, none, none, none, none,
  none, none, some w510, some w22, some w484, none, none, none, none, none, none, none,
  none, some w146, some w1945, none, none, none, none, none, none, none, none, none,
  some w159, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w23620, some w23746, some w23930, some w10000, none,
  none, none, none, none, none, none, some w2281, some w4967, some w515, none, none, none,
  none, none, none, none, none, some w8397, some w2282, none, none, none, none, none,
  none, none, none, none, some w1865
]
private def group13_pathWords47 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 444690879025, 509115388465, 0, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  654820287250, 0, 0, 0, 0, 320385470995, 371390562835, 444690878995, 509115388435,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  509115306580, 0, 654820119460, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 20024021523, 23229776403, 27793179155,
  31819710995, 0, 0, 0, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 0, 0, 0, 0, 0, 0,
  0, 27793174821, 31819706661, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1251501347, 1451861027,
  1754939923, 2019901971, 0, 0, 0, 0, 0, 0, 0,
  1451860772, 1754935588, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 1754935589, 2023371045, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371350
]⟩

private def group13_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451381895831, group13_pathWords47, 2, [2, 3, 4, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group13_pathWords47.checked 18451381895831 = true from checked_of_cells (cells := group13_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w1488, some w1, some w1235, some w415, some w1262, some w19562, none, some w152, some w11, none, none,
  none, some w1234, none, some w1261, some w19561, none, some w151, none, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w1471, some w30973, none,
  none, none, none, none, none, none, none, none, some w1492, none, none, none,
  none, none, none, none, none, none, none, some w1493, some w32204, none, none, none,
  none, none, none, none, none, none, some w1530, none, none, none, none, none,
  none, none, none, none, none, some w1563, none, none, none, none, none, none,
  none, none, none, none, none, some w25819, some w489, some w26331, some w14, some w26979, some w1976, some w290,
  some w3849, some w141, none, none, some w17, some w18166, some w15, some w26978, some w1975, some w292, some w3848, some w142,
  none, none, none, none, some w4991, some w554, some w5255, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, some w162, some w2174, none, none, none, none,
  none, some w26977, some w2445, none, none, none, none, none, none, none, none, none,
  some w3533, some w2602, none, none, none, none, none, none, none, none, none, some w4167,
  some w2345, some w29416, none, none, none, none, none, none, none, none, some w28829, some w2347,
  none, none, none, none, none, none, none, none, none, some w29417, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3260, none, some w1615, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w24860
]
private def group13_pathWords48 : PathTable 10 := ⟨#[
  0, 157463045425, 251665994785, 320385471265, 371390562865, 444690879265, 509115388705, 0, 654820287265,
  728121033265, 0, 0, 0, 320385471250, 0, 444690879250, 509115388690, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690866485, 509115375925, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517984097110, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591164159335, 662533527175, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662533527160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 704931784585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9841435953, 15729054753, 20024021793, 23211909921, 28079051553, 32374018849, 36344996641,
  40908399393, 45507564321, 0, 0, 15729124674, 20024021778, 23211909906, 28079051538, 32374018834,
  36344996626, 40908399378, 45507564306, 0, 0, 0, 0, 23229776403, 27793179155,
  31819710995, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 40926261540, 45506441508, 0, 0, 0, 0,
  0, 28079038773, 32374006069, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32374006614, 36947759958, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36947768679, 41408345447, 44058236551, 0,
  0, 0, 0, 0, 0, 0, 0, 41408345448, 44058236536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44058236553, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1985258258, 0, 2557891346, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2588030311
]⟩

private def group13_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451381895959, group13_pathWords48, 3, [1, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group13_pathWords48.checked 18451381895959 = true from checked_of_cells (cells := group13_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, none, some w4027, none, some w152, some w11, none, none,
  none, some w2, none, none, none, none, some w151, none, none, none, none, none,
  some w195, none, some w3082, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, none, none, none, none, none, none, some w4, some w198, none,
  some w3089, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w1764, some w3399, some w290,
  some w3849, some w41, none, none, some w17, some w349, some w15, none, some w3664, some w292, some w3848, none,
  none, none, none, some w4139, some w4991, some w554, some w5255, some w4797, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, some w266, some w6940, none, none, none, none, none,
  none, some w671, some w21, some w5552, some w28524, none, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230, some w1307, none, none, none, none, none, none, none,
  none, none, some w5222
]
private def group13_pathWords49 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 0, 517984313905, 0, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 517984313875,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 654816918085, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27793179185, 32318464801, 36344996641,
  40908399393, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 32318464786,
  36344996626, 40908399378, 0, 0, 0, 0, 20024091155, 23229776403, 27793179155,
  31819710995, 36947976723, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 36946650708, 40926057380, 0, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 36341627461, 40905030213, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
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
  0, 0, 0, 0, 0, 0, 2309165671, 2586985831, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586985832
]⟩

private def group13_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451381897751, group13_pathWords49, 3, [6, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group13_pathWords49.checked 18451381897751 = true from checked_of_cells (cells := group13_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3555, none, some w2361, none, some w152, some w11, none, none,
  none, some w2, some w3554, none, some w2360, none, some w151, none, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4560, some w489, some w2881, some w18182, some w1764, some w3399, some w2983,
  some w3849, some w41, none, none, some w17, some w2880, some w18181, none, some w3664, some w2982, some w3848, none,
  none, none, none, none, some w4991, some w554, some w5255, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, none, some w165, none, none, none, none,
  none, some w671, some w21, some w6140, some w160, some w2084, none, none, none, none, none, none,
  some w5007, some w23, none, none, none, none, none, none, none, none, none, some w5021,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1814, none, some w7810, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w14719
]
private def group13_pathWords50 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 363621475105, 0, 517984314145, 0, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 363621475090, 0, 517984314130, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9841440305, 15729054753, 20024091425, 22726337313, 27793179185, 32318464801, 36947976993,
  40908399393, 45507564577, 0, 0, 15729124674, 20024091410, 22726337298, 0, 32318464786,
  36947976978, 40908399378, 0, 0, 0, 0, 0, 23229776403, 27793179155,
  31819710995, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 36947759973, 40926122565, 45506302533, 0, 0, 0,
  0, 0, 0, 32374006070, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36947759975, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985258273,
  0, 2588238625, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2588021607
]⟩

private def group13_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451381899799, group13_pathWords50, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group13_pathWords50.checked 18451381899799 = true from checked_of_cells (cells := group13_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w2689, some w5065, some w2561, some w152, some w11, none, none,
  none, some w2, none, none, none, none, some w151, none, none, none, none, none,
  some w195, some w2034, none, some w2045, some w32223, some w0, none, none, none, none, some w7, none,
  some w3869, some w97, some w3568, none, none, none, none, none, none, some w4, some w198, none,
  some w31878, none, none, none, none, none, none, none, some w5, none, some w2266, none,
  none, none, none, none, none, none, none, some w6, some w31877, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w342, none, none, some w3399, none,
  some w3849, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w484, none, some w343, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w28534, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w23622,
  none, none, some w1814, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, none, some w5223, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group13_pathWords51 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 435043201585, 490790754865, 591167648305, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 435043201555, 0,
  591167648275, 662589436435, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  489956148820, 591146415700, 662249637460, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 654565259845, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654748918870, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 654534390055, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18631729953, 0, 0, 32318464801, 0,
  40908399393, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 31819706660, 0, 41390601812, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40908399399, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1251501857, 0, 0, 1985258273,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 0, 2586998356, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group13_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451381961239, group13_pathWords51, 2, [0, 3, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group13_pathWords51.checked 18451381961239 = true from checked_of_cells (cells := group13_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w30369, some w1927, some w4196, some w1752, some w32225, some w11, none, none,
  none, some w2, some w30368, some w1926, none, some w1751, some w32224, none, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, some w2265,
  some w32209, some w3739, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, some w247, some w3331, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2250, none, some w3399, none,
  none, some w29461, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w21, none, none, some w189, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w5050, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1640, none, some w1814, none, none, some w5507, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1139, none, none, some w1539, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group13_pathWords52 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 363621413665, 435043201825, 496765391905, 591167648545, 662589436705,
  728121033265, 0, 0, 0, 298089816850, 363621413650, 435043201810, 0, 591167648530,
  662589436690, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 591164159845, 662533535845, 728105161285, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728103133495, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 22726341409, 0, 32318464801, 0,
  0, 44114146081, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373936709, 0, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45506445879, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1451860769, 0, 1985258273,
  0, 0, 2757128993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333, 0, 0, 2844209733, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group13_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451382026775, group13_pathWords52, 2, [0, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group13_pathWords52.checked 18451382026775 = true from checked_of_cells (cells := group13_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w2508, some w1, some w2131, some w30471, some w7447, some w30863, none, some w152, some w11, none, none,
  none, some w2130, none, none, none, none, some w151, none, none, none, none, none,
  some w30470, some w2552, some w30862, none, none, some w0, none, none, none, none, some w2688, some w155,
  some w2770, none, none, none, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w3320, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w2616, none, none, none, none, none,
  none, none, none, none, none, some w2702, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w3973, some w18373, some w3399, some w290,
  some w3849, some w41, none, none, some w17, some w349, some w4143, some w18372, some w3664, some w292, some w3848, none,
  none, none, none, none, some w4991, some w554, some w5255, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, none, none, none, none, none, none,
  none, some w671, some w21, none, none, none, none, none, none, none, none, none,
  some w96, some w23, some w1250, some w9374, none, none, none, none, none, none, none, some w286,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w5577,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1814, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w3647
]
private def group13_pathWords53 : PathTable 10 := ⟨#[
  0, 156085295665, 251665994785, 298341475105, 375417094705, 435815072305, 504266113585, 0, 654820287265,
  728121033265, 0, 0, 0, 298341475090, 0, 0, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 375417094675, 435815072275, 504266113555,
  0, 0, 728121033235, 0, 0, 0, 0, 375417090340, 435815067940,
  504266109220, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249428870, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428840, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386211465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23463568161, 28040274721, 32318464801, 36344996641,
  40908399393, 45507564577, 0, 0, 15729124674, 18631729938, 23463568146, 28040274706, 32318464786,
  36344996626, 40908399378, 0, 0, 0, 0, 0, 23229776403, 27793179155,
  31819710995, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 0, 0, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390589302, 43774138246, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774138216,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985258273,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586911831
]⟩

private def group13_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451382419991, group13_pathWords53, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group13_pathWords53.checked 18451382419991 = true from checked_of_cells (cells := group13_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, none, some w5612, none, some w152, some w11, none, none,
  none, some w2, none, none, none, none, some w151, none, none, none, none, none,
  some w195, none, some w4024, none, some w3725, some w0, none, none, none, none, some w7, none,
  none, none, some w62, none, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w3879, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w5516, some w489, some w342, some w14, some w1764, some w3399, some w290,
  some w3849, some w41, none, none, some w17, some w349, some w15, none, some w3664, some w292, some w3848, none,
  none, none, none, none, some w4991, some w554, some w5255, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, some w584, some w326, none, none, none, none,
  none, some w671, some w21, none, some w282, none, none, none, none, none, none, none,
  some w96, some w23, some w5564, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1814, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group13_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 0, 508226535985, 0, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 508226535955,
  0, 662589374995, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 653392495975, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10861496881, 15729054753, 18631729953, 23211909921, 27793179185, 32318464801, 36344996641,
  40908399393, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 32318464786,
  36344996626, 40908399378, 0, 0, 0, 0, 0, 23229776403, 27793179155,
  31819710995, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40837030998, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985258273,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group13_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451386090007, group13_pathWords54, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group13_pathWords54.checked 18451386090007 = true from checked_of_cells (cells := group13_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, none, some w2180, none, some w2228, some w11, none, none,
  none, some w2, none, none, some w2179, none, some w2227, none, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, none,
  some w2366, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w3829, some w3399, some w290,
  some w28848, some w3296, none, none, some w17, some w349, some w15, some w3828, some w3664, some w292, some w28847, some w3295,
  none, none, none, none, some w4991, some w554, some w5255, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, none, none, none, none, none, none,
  none, some w671, some w21, none, some w6505, some w4826, none, none, none, none, none, none,
  some w96, some w23, some w6158, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1814, none, none, some w25265, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group13_pathWords55 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 0, 508226536225, 0, 662589375265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508226536210, 0,
  662589375250, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 662533539685, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27190199073, 32318464801, 36344996641,
  41411838753, 44114084641, 0, 0, 15729124674, 18631729938, 23211909906, 27190199058, 32318464786,
  36344996626, 41411838738, 44114084626, 0, 0, 0, 0, 23229776403, 27793179155,
  31819710995, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 0, 0, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 41408497509, 44058249061, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41408346230, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985258273,
  0, 0, 2757133089, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group13_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451390284311, group13_pathWords55, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group13_pathWords55.checked 18451390284311 = true from checked_of_cells (cells := group13_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, none, some w132, none, some w152, some w11, none, none,
  none, some w2, none, none, some w131, none, some w151, none, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, none,
  some w196, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w2805, some w245, some w3399, some w290,
  some w3849, some w41, none, none, some w17, some w349, some w2884, some w258, some w3664, some w292, some w3848, none,
  none, none, none, none, some w4991, some w554, some w5255, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, none, none, none, none, none, none,
  none, some w671, some w21, none, some w1484, some w734, none, none, none, none, none, none,
  some w96, some w23, some w882, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1814, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group13_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 0, 508224447265, 0, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211582241, 27188110113, 32318464801, 36344996641,
  40908399393, 45507564577, 0, 0, 15729124674, 18631729938, 23211582226, 27188110098, 32318464786,
  36344996626, 40908399378, 0, 0, 0, 0, 0, 23229776403, 27793179155,
  31819710995, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 0, 0, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590070, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985258273,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group13_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451398672919, group13_pathWords56, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group13_pathWords56.checked 18451398672919 = true from checked_of_cells (cells := group13_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, none, some w3870, none, some w152, some w11, none, none,
  none, some w2, none, none, none, none, some w151, none, none, none, none, none,
  some w195, none, some w2511, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, none, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w2267, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w3059, some w3399, some w290,
  some w3849, some w41, none, none, some w17, some w349, some w15, some w3151, some w3664, some w292, some w3848, none,
  none, none, none, none, some w4991, some w3391, some w5255, none, some w16, some w392, none, none,
  none, none, some w510, some w406, some w484, none, none, none, none, none, none, none,
  none, some w671, some w21, none, none, none, none, none, none, none, none, none,
  some w96, some w23, some w1710, some w1069, none, none, none, none, none, none, none, some w115,
  some w35, some w5578, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1814, none, some w7803, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group13_pathWords57 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 0, 508292645425, 0, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 508292645395,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249429095, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27788616481, 32318464801, 36344996641,
  40908399393, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 27788616466, 32318464786,
  36344996626, 40908399378, 0, 0, 0, 0, 0, 23229776403, 27256308243,
  31819710995, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27256303908, 31819706660, 0, 0, 0, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391773814, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138471, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985258273,
  0, 2555683617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group13_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451415450135, group13_pathWords57, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group13_pathWords57.checked 18451415450135 = true from checked_of_cells (cells := group13_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w1774, some w1, some w3, some w592, none, none, some w1472, some w152, some w13, none, none,
  none, some w2, some w591, none, none, none, some w151, some w12, none, none, none, none,
  some w195, none, none, some w1956, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, none, none,
  none, some w32652, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1804, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w2072, some w291, some w14, some w1142, some w2672, some w290,
  some w80, some w41, none, none, some w17, some w51, some w15, some w1128, none, some w292, some w85, some w204,
  none, none, none, some w134, some w1024, some w554, some w2808, some w4791, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, none, some w474, none, none, none, none,
  none, some w87, some w21, none, none, some w588, none, none, none, none, none, none,
  some w96, some w23, none, some w29432, none, none, none, none, none, none, none, some w115,
  some w35, some w2549, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1223,
  none, some w5795, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group13_pathWords58 : PathTable 10 := ⟨#[
  0, 178365221425, 251665994785, 298089816865, 371390563105, 0, 0, 581519517985, 654820287265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 0, 0, 0,
  654820287250, 728121033490, 0, 0, 0, 0, 371390562835, 0, 0,
  581519970835, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 705199441765, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726406551160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 14049315105, 18630611505, 23211909921, 27793179425, 31763704097, 36344996641,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793179410, 0,
  36344996626, 40926266130, 45507564594, 0, 0, 0, 18630611475, 23211910179, 27793179155,
  31764156947, 36344998179, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 44074965110, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45400409447, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271560211, 0, 2844222787, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group13_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451851657783, group13_pathWords58, 3, [2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group13_pathWords58.checked 18451851657783 = true from checked_of_cells (cells := group13_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w1774, some w1, some w3, some w415, some w4842, none, some w2559, some w152, some w11, none, none,
  none, some w2, none, none, none, none, some w151, none, none, none, none, some w3301,
  some w195, some w3560, none, some w1956, none, some w0, none, none, none, none, some w7, some w109,
  none, none, some w3881, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w5239, some w14, some w6115, some w15124, some w290,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, some w292, some w1201, none,
  none, none, none, some w134, some w1024, some w554, some w5821, some w4791, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w7908, some w11487, some w474, none, none, none, none,
  none, some w146, some w21, none, none, some w588, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, none, none, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1198
]
private def group13_pathWords59 : PathTable 10 := ⟨#[
  0, 178365221425, 251665994785, 298089816865, 371390562865, 444690879025, 0, 581519970865, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  654820287250, 0, 0, 0, 0, 320385470995, 371390562835, 444690878995, 0,
  581519970835, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 654820119460, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 20024091937, 23211909921, 27793179937, 32374018609, 36344996641,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36344996626, 40926267954, 0, 0, 0, 0, 18630611475, 23211910179, 27793179155,
  32374018579, 36344998179, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36344828836, 40926258084, 43798525524, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 0,
  0, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844222756
]⟩

private def group13_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451851657879, group13_pathWords59, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group13_pathWords59.checked 18451851657879 = true from checked_of_cells (cells := group13_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w1774, some w1, some w3, some w3555, none, some w2361, some w2559, some w152, some w11, none, none,
  none, some w2, some w3554, none, some w2360, none, some w151, none, none, none, none, none,
  some w195, none, none, some w1956, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, some w4643, some w19635,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w19895, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4560, some w6089, some w2881, some w14, some w1764, some w6464, some w2983,
  some w7397, some w41, none, none, some w17, some w2880, some w15, none, some w4585, some w2982, some w1201, none,
  none, none, none, some w134, some w1024, some w554, some w2808, some w4791, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1643, some w18610, none, some w165, none, none, none, none,
  none, some w87, some w21, some w1872, some w160, some w475, none, none, none, none, none, none,
  some w5007, some w23, none, none, none, none, none, none, none, none, none, some w5021,
  some w35, some w29447, none, none, none, none, none, none, none, none, some w6504, some w37,
  none, none, none, none, none, none, none, none, none, some w6524, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w4117, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4550
]
private def group13_pathWords60 : PathTable 10 := ⟨#[
  0, 178365221425, 251665994785, 298089816865, 363621475105, 0, 517984314145, 581519970865, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 363621475090, 0, 517984314130, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  581519970835, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 517984097125, 581482748485, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 705820699015, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9841440305, 14621975585, 20024091425, 23211909921, 27793179185, 31764156977, 36947976993,
  40926159905, 45507564577, 0, 0, 15729124674, 20024091410, 23211909906, 0, 32374019634,
  36947976978, 40926267954, 0, 0, 0, 0, 18630611475, 23211910179, 27793179155,
  31764156947, 36344998179, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32365426260, 36342671780, 0, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36343288389, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32374006070, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36947759975, 41390589287, 44113799559, 0,
  0, 0, 0, 0, 0, 0, 0, 41408345720, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44058240905, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450742321, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2737407845
]⟩

private def group13_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451851661847, group13_pathWords60, 3, [0, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group13_pathWords60.checked 18451851661847 = true from checked_of_cells (cells := group13_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w1774, some w5312, some w3, none, some w30586, none, some w2559, some w152, some w5094, none, none,
  none, some w2, none, some w6192, none, some w5621, some w151, none, none, none, none, none,
  none, some w5608, none, some w1956, none, some w5093, none, none, none, none, some w5320, none,
  none, some w311, none, some w135, none, none, none, none, none, some w5325, none, none,
  none, none, none, none, none, none, none, none, some w5332, some w31301, some w7003, none,
  none, none, none, none, none, none, none, some w5340, none, none, none, none,
  none, none, none, none, none, none, some w5625, some w32661, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w25927, some w291, some w14, none, some w6464, some w290,
  some w2985, some w7980, none, none, some w5796, some w51, some w15, some w7322, none, some w292, some w15347, none,
  none, none, none, some w134, some w18183, some w7865, some w2808, some w7380, some w15346, some w7981, none, none,
  none, none, some w6102, some w9236, none, some w2980, some w928, some w4014, none, none, none, none,
  none, some w6113, some w5818, some w27640, some w10268, some w588, none, none, none, none, none, none,
  some w6469, some w7915, some w11479, none, none, none, none, none, none, none, none, some w6134,
  some w5278, none, none, none, none, none, none, none, none, none, some w6142, some w29449,
  none, none, none, none, none, none, none, none, none, some w29451, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, none, some w17516, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12576
]
private def group13_pathWords61 : PathTable 10 := ⟨#[
  0, 178365221425, 250272516385, 298089816865, 0, 435036526705, 0, 581519970865, 654820287265,
  705825378865, 0, 0, 0, 298089816850, 0, 435043201330, 0, 591167648050,
  654820287250, 0, 0, 0, 0, 0, 0, 435043201315, 0,
  581519970835, 0, 705825378835, 0, 0, 0, 0, 371390026660, 0,
  0, 591147398740, 0, 700391650900, 0, 0, 0, 0, 0,
  444682287685, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517846836310, 580142081110, 654733190230, 0, 0, 0, 0,
  0, 0, 0, 0, 588967986535, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 627394762360, 705824895640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13583537777, 18630611505, 23211909921, 0, 31764156977, 36344996641,
  40926267953, 44114086177, 0, 0, 15642032274, 18630613554, 23211909906, 27190200082, 0,
  36344996626, 41411834162, 0, 0, 0, 0, 18630611475, 22726340899, 27190200083,
  31764156947, 36947978003, 41411834147, 44114086179, 0, 0, 0, 0, 23211877284,
  27792642980, 0, 36812453460, 41391584852, 45402388052, 0, 0, 0, 0,
  0, 27792652869, 32365427269, 36258880069, 40920824389, 43774478181, 0, 0, 0,
  0, 0, 0, 32365585494, 36810499158, 40920917078, 0, 0, 0,
  0, 0, 0, 0, 0, 36813030759, 39212172647, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 39252678264, 44114055832,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44114055977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 0,
  2271562289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2300671572
]⟩

private def group13_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451851690503, group13_pathWords61, 3, [0, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group13_pathWords61.checked 18451851690503 = true from checked_of_cells (cells := group13_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w1774, some w1, some w3, some w415, some w1927, none, some w1752, some w152, some w11, none, none,
  none, some w2, none, some w1926, none, some w1751, some w151, none, none, none, none, none,
  some w195, none, none, some w1956, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, none, some w2265,
  none, none, none, none, none, none, none, none, some w5, some w19631, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w32664, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w18011, some w18049, some w2117, some w2250, some w1764, some w6464, some w290,
  some w3167, some w41, none, none, some w17, some w51, some w2331, some w7323, none, some w292, some w3290, none,
  none, none, none, some w134, some w1024, some w554, some w2808, some w4791, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w2294, none, some w2083, none, none, none, none,
  none, some w87, some w21, some w18581, some w5853, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w19137, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w751, none, some w5507, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group13_pathWords62 : PathTable 10 := ⟨#[
  0, 178365221425, 251665994785, 298089816865, 371390562865, 435043201825, 0, 591167648545, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 435043201810, 0, 591167648530,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  581519970835, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 591164159845, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 580645397590, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 705825018520, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11178174257, 14870161697, 18630289697, 22726341409, 27793179185, 31764156977, 36344996641,
  41411834657, 45507564577, 0, 0, 15729124674, 18630613554, 22726341394, 27190200114, 0,
  36344996626, 41411834642, 0, 0, 0, 0, 18630611475, 23211910179, 27793179155,
  31764156947, 36344998179, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36810487380, 0, 45400421972, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36290337349, 41408345957, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44114063657, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560241, 0, 2757128993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group13_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451851788823, group13_pathWords62, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group13_pathWords62.checked 18451851788823 = true from checked_of_cells (cells := group13_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w1774, some w1, some w3, some w415, some w84, none, some w2559, some w152, some w11, none, none,
  none, some w2, none, some w83, none, none, some w151, none, none, none, none, none,
  some w195, none, none, some w1956, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, none, none, some w1254,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w202, some w1764, some w6464, some w290,
  some w79, some w41, none, none, some w17, some w51, some w203, some w692, none, some w292, some w1201, none,
  none, none, none, some w134, some w11299, some w554, some w2808, some w4791, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, none, some w474, none, none, none, none,
  none, some w87, some w21, some w1066, some w896, some w2217, none, none, none, none, none, none,
  some w96, some w23, none, some w2082, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14515, none, none, some w1223,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631
]
private def group13_pathWords63 : PathTable 10 := ⟨#[
  0, 178365221425, 251665994785, 298089816865, 371390562865, 434991899425, 0, 581519970865, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  581519970835, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 22675039009, 27793179185, 31764156977, 36344996641,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  36344996626, 40926267954, 0, 0, 0, 0, 18630611475, 23207776787, 27793179155,
  31764156947, 36344998179, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 41390589797, 43774478149, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43798525014, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1417187859,
  0, 0, 2271560211, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637
]⟩

private def group13_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451851919895, group13_pathWords63, 3, [2, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group13_pathWords63.checked 18451851919895 = true from checked_of_cells (cells := group13_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch28 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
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
  none, some w1774, some w1, some w3, some w415, some w7447, none, some w2559, some w152, some w11, none, none,
  none, some w2, none, none, none, none, some w151, none, none, none, none, none,
  some w195, some w2552, none, some w1956, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w18010, some w414, some w274, some w14, some w302, some w6464, some w290,
  some w4602, some w41, none, none, some w17, some w273, some w15, some w303, none, some w292, some w5030, none,
  none, none, none, some w134, some w5526, some w554, some w2808, some w18597, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, none, some w474, none, none, none, none,
  none, some w87, some w21, none, none, some w588, none, none, none, none, none, none,
  some w96, some w23, some w1250, some w2899, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17360, none, some w1223,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140
]
private def group14_pathWords0 : PathTable 10 := ⟨#[
  0, 178365221425, 251665994785, 298089816865, 371390562865, 435815072305, 0, 581519970865, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 435815072275, 0,
  581519970835, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147758129, 15729120289, 18648507169, 23211909921, 27238441761, 31764156977, 36344996641,
  40925176609, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  36344996626, 40925176594, 0, 0, 0, 0, 18630611475, 23498211859, 27793179155,
  31764156947, 36327559699, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390589302, 43774478166, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1702400531, 0, 2271560211, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262
]⟩

private def group14_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451852182039, group14_pathWords0, 3, [2, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group14_pathWords0.checked 18451852182039 = true from checked_of_cells (cells := group14_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w1774, some w1, some w3, some w415, none, some w5612, some w2559, some w152, some w11, none, none,
  none, some w2, none, none, none, none, some w151, none, none, none, none, none,
  some w195, none, some w4024, some w1956, some w3725, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w3879, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w5516, some w4766, some w291, some w14, some w1764, some w5541, some w290,
  some w5036, some w41, none, none, some w17, some w51, some w15, none, none, some w292, some w1201, none,
  none, none, none, some w134, some w1024, some w554, some w2808, some w4791, some w16, some w5044, none, none,
  none, none, some w73, some w22, none, none, some w584, some w326, none, none, none, none,
  none, some w87, some w21, none, some w282, some w588, none, none, none, none, none, none,
  some w96, some w23, some w5564, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w193, some w11198, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25260
]
private def group14_pathWords1 : PathTable 10 := ⟨#[
  0, 178365221425, 251665994785, 298089816865, 371390562865, 0, 508226535985, 581519970865, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 508226535955,
  581519970835, 662589374995, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 653392495975, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10861496881, 15642032161, 18630611505, 23211909921, 27793179185, 31764158497, 36344996641,
  41411835937, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36344996626, 40926267954, 0, 0, 0, 0, 18630611475, 23211910179, 27793179155,
  31764156947, 36344998179, 40926265875, 44114084371, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41390606181, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40837030998, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2557891617, 2757130273, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2757130281
]⟩

private def group14_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451855852055, group14_pathWords1, 3, [0, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group14_pathWords1.checked 18451855852055 = true from checked_of_cells (cells := group14_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w1774, some w1, some w3, some w415, none, some w31054, some w2559, some w152, some w11, none, none,
  none, some w2, none, none, none, none, some w151, none, none, none, none, none,
  some w195, none, some w31053, some w1956, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w25872, some w489, some w342, some w14, some w1764, some w3399, some w290,
  some w3849, some w41, none, none, some w17, some w349, some w15, none, some w3664, some w292, some w3848, none,
  none, none, none, some w134, some w4991, some w554, some w5255, some w27624, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, none, some w474, none, none, none, none,
  none, some w671, some w21, none, none, some w588, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1814, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group14_pathWords2 : PathTable 10 := ⟨#[
  0, 178365221425, 251665994785, 298089816865, 371390562865, 0, 517095461425, 581519970865, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 517095461395,
  581519970835, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11146709553, 15729054753, 18631729953, 23211909921, 27793179185, 32318464801, 36344996641,
  40908399393, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 32318464786,
  36344996626, 40908399378, 0, 0, 0, 0, 18630611475, 23229776403, 27793179155,
  31819710995, 36059124243, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985258273,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group14_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451918766615, group14_pathWords2, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group14_pathWords2.checked 18451918766615 = true from checked_of_cells (cells := group14_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, none, none, some w1328, some w152, some w11, none, none,
  some w19354, some w2, some w30425, none, none, some w5078, some w151, some w19898, none, none, none, none,
  some w195, none, none, some w5077, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w461, none, none, none, none, none, some w4, none, none,
  none, some w32651, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1739, some w139, some w14, some w1764, some w2539, some w290,
  some w79, some w41, none, none, some w1268, some w683, some w15, some w26876, some w10176, some w292, some w1201, some w15413,
  none, none, none, some w678, some w1024, some w554, some w10175, some w8536, some w16, some w15414, none, none,
  none, none, some w1320, some w22, none, none, none, some w1746, none, none, none, none,
  none, some w1479, some w21, none, none, some w1203, none, none, none, none, none, none,
  some w1502, some w23, none, some w29426, none, none, none, none, none, none, none, some w1467,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w1505, some w37,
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
private def group14_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 0, 0, 581519424145, 654820287265,
  728121033265, 0, 0, 250272516370, 298089816850, 371389971010, 0, 0, 581519970610,
  654820287250, 705825378610, 0, 0, 0, 0, 371390562835, 0, 0,
  581519970595, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 704963512165, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13494548625, 18630613553, 23211909921, 27793179185, 31763610257, 36344996641,
  40926265905, 45507564577, 0, 0, 13313205570, 18630611250, 23211909906, 27792587330, 31764156722,
  36344996626, 40926267954, 44114086162, 0, 0, 0, 18630611235, 23211910179, 27793179155,
  31764156707, 36344998163, 40926265875, 44114086163, 0, 0, 0, 0, 23211873060,
  27793174820, 0, 0, 0, 43781748308, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 0, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 0, 44060219510, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 43774137976,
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

private def group14_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451583222295, group14_pathWords3, 3, [1, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group14_pathWords3.checked 18451583222295 = true from checked_of_cells (cells := group14_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w592, none, none, some w2091, some w152, some w13, none, none,
  none, some w2, some w591, none, none, some w2090, some w151, some w12, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  none, some w3327, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1142, some w3833, some w290,
  some w80, some w41, none, none, some w17, some w121, some w15, some w1128, some w3661, some w292, some w85, some w204,
  none, none, none, none, some w1024, some w554, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, none, none, none, none, none, none,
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
private def group14_pathWords4 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390563105, 0, 0, 581519971105, 654820287265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 0, 0, 581519971090,
  654820287250, 728121033490, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 704932054885, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27793179425, 31764157217, 36344996641,
  40926266145, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 27793179410, 31764157202,
  36344996626, 40926266130, 45507564594, 0, 0, 0, 0, 23211910179, 27793179155,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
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

private def group14_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18452388528695, group14_pathWords4, 3, [1, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group14_pathWords4.checked 18452388528695 = true from checked_of_cells (cells := group14_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w4400, some w30729, none, some w2091, some w152, some w2620, none, none,
  none, some w2, none, none, none, some w2090, some w151, some w2619, none, none, none, some w3301,
  some w195, some w3560, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w31412, some w3881, none, none, none, none, none, none, some w4, none, none,
  none, some w3327, none, none, none, none, none, none, some w5, none, none, some w32656,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w8497, some w3833, some w290,
  some w79, some w41, none, none, some w17, some w121, some w15, some w26884, some w3661, some w292, some w1201, some w5292,
  none, none, none, some w5240, some w1024, some w554, some w5821, some w27769, some w16, some w176, none, none,
  none, none, some w156, some w22, some w352, some w7908, some w11487, some w2218, none, none, none, none,
  none, some w146, some w21, none, none, some w8612, none, none, none, none, none, none,
  some w159, some w23, none, some w6177, none, none, none, none, none, none, none, some w200,
  some w35, some w187, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4558
]
private def group14_pathWords5 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390129185, 444683928865, 0, 581519971105, 654820287265,
  705825379105, 0, 0, 0, 298089816850, 0, 0, 0, 581519971090,
  654820287250, 705825379090, 0, 0, 0, 320385470995, 371390562835, 444690878995, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 581517261220, 654820119460, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 704932054885, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 705751652470, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792745505, 31764157217, 36344996641,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 27792745554, 31764157202,
  36344996626, 40926267954, 44114086194, 0, 0, 0, 20024091939, 23211910179, 27793179155,
  32374018579, 36344842899, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 32373936724, 36344828836, 40926258084, 43914847524, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 44060739429, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 44058253430, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2844222755
]⟩

private def group14_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18452388528791, group14_pathWords5, 3, [2, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group14_pathWords5.checked 18452388528791 = true from checked_of_cells (cells := group14_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w1488, some w1, some w1235, some w4400, some w1262, none, some w2091, some w152, some w2620, none, none,
  none, some w1234, none, some w1261, none, some w2090, some w151, some w2619, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w1471, none, none,
  none, some w3327, none, none, none, none, none, none, some w1492, none, none, none,
  none, none, none, none, none, none, none, some w1493, none, none, none, none,
  none, none, none, none, none, none, some w1530, some w89, none, none, none, none,
  none, none, none, none, none, some w1563, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w1976, some w290,
  some w79, some w141, none, none, some w17, some w121, some w15, some w4998, some w1975, some w292, some w1201, some w142,
  none, none, none, none, some w1024, some w554, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, some w162, some w365, none, none, none, none,
  none, some w3529, some w2445, none, none, some w8612, none, none, none, none, none, none,
  some w3533, some w2602, none, some w6177, none, none, none, none, none, none, none, some w4167,
  some w2345, some w187, none, none, none, none, none, none, none, none, some w4376, some w2347,
  none, none, none, none, none, none, none, none, none, some w4621, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w10022, none, some w2437, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w14783
]
private def group14_pathWords6 : PathTable 10 := ⟨#[
  0, 157463045425, 251665994785, 320385471265, 371390129185, 444690879265, 0, 581519971105, 654820287265,
  705825379105, 0, 0, 0, 320385471250, 0, 444690879250, 0, 581519971090,
  654820287250, 705825379090, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690866485, 0, 0, 0, 704932054885, 0, 0, 0, 0,
  0, 0, 517984097110, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591164159335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662533527160, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 704931784585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792725025, 32374018849, 36344996641,
  40926265905, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793179954, 32374018834,
  36344996626, 40926267954, 45507564306, 0, 0, 0, 0, 23211910179, 27793179155,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793179189, 32374006069, 0, 0, 44060739429, 0, 0, 0,
  0, 0, 0, 32374006614, 36947759958, 0, 44058253430, 0, 0,
  0, 0, 0, 0, 0, 36947768679, 41408345447, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41408484984, 44058236536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44060469129, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2309247777, 0, 2844222769, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2753779320
]⟩

private def group14_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18452388528919, group14_pathWords6, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group14_pathWords6.checked 18452388528919 = true from checked_of_cells (cells := group14_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w4400, none, some w31080, some w2091, some w152, some w2620, none, none,
  none, some w2, none, none, none, some w2090, some w151, some w2619, none, none, none, none,
  some w195, none, some w3082, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, none, none, none, none, none, none, some w4, none, some w31370,
  some w3089, some w3327, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w32659, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w8497, some w3833, some w290,
  some w79, some w41, none, none, some w17, some w121, some w15, none, some w3661, some w292, some w1201, some w5292,
  none, none, none, some w4139, some w1024, some w554, some w6473, some w4797, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1481, some w266, some w6940, none, none, none, none, none,
  none, some w191, some w21, some w5552, some w6492, some w2989, none, none, none, none, none, none,
  some w222, some w23, none, some w6177, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230, none, some w351, none, none, none, none, none, none,
  none, none, none, some w2739
]
private def group14_pathWords7 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390129185, 0, 517873096225, 581519971105, 654820287265,
  705825379105, 0, 0, 0, 298089816850, 0, 0, 0, 581519971090,
  654820287250, 705825379090, 0, 0, 0, 0, 371390562835, 0, 517984313875,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581466036805, 654816918085, 704932054885, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 705819654535, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792745505, 31764157217, 36344996641,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 31764157202,
  36344996626, 40926267954, 44114086194, 0, 0, 0, 20024091155, 23211910179, 27793179155,
  32374019619, 36947976723, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32366470740, 36946650708, 40926057380, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36341627461, 40926067269, 43914846789, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 44058253430, 0, 0,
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
  0, 0, 0, 0, 0, 0, 2309165671, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838570616
]⟩

private def group14_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18452388530711, group14_pathWords7, 3, [6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group14_pathWords7.checked 18452388530711 = true from checked_of_cells (cells := group14_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3555, none, some w2361, some w2091, some w152, some w2620, none, none,
  none, some w2, some w3554, none, some w2360, some w2090, some w151, some w2619, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w4643, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4560, some w150, some w2881, some w14, some w8497, some w3833, some w2983,
  some w7397, some w41, none, none, some w17, some w2880, some w15, none, some w3661, some w2982, some w1201, some w5292,
  none, none, none, none, some w1024, some w554, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, none, some w165, none, none, none, none,
  none, some w191, some w21, some w6140, some w160, some w475, none, none, none, none, none, none,
  some w5007, some w23, none, some w6177, none, none, none, none, none, none, none, some w5021,
  some w35, some w187, none, none, none, none, none, none, none, none, some w6504, some w37,
  none, none, none, none, none, none, none, none, none, some w6524, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w7810, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17825
]
private def group14_pathWords8 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 363621475105, 0, 517984314145, 581519971105, 654820287265,
  705825379105, 0, 0, 0, 298089816850, 363621475090, 0, 517984314130, 581519971090,
  654820287250, 705825379090, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517984097125, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9841440305, 15442793505, 20024091425, 23211909921, 27792745505, 31764157217, 36947976993,
  40926159905, 45507564577, 0, 0, 15729124674, 20024091410, 23211909906, 0, 31764157202,
  36947976978, 40926267954, 44114086194, 0, 0, 0, 0, 23211910179, 27793179155,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36947759973, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32374006070, 36946650198, 0, 44058253430, 0, 0,
  0, 0, 0, 0, 0, 36947759975, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41408345720, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44058240905, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2588238625, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2753783689
]⟩

private def group14_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18452388532759, group14_pathWords8, 3, [0, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group14_pathWords8.checked 18452388532759 = true from checked_of_cells (cells := group14_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, some w2091, some w152, some w2620, none, none,
  none, some w2, some w136, none, none, some w2090, some w151, some w2619, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, none,
  none, some w3327, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, none, none, none, none, none, some w18615,
  some w4605, some w29474, none, none, none, none, none, none, none, some w18614, some w4604, some w29473,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w509, some w1795,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, some w4529, none, none,
  none, none, none, some w7792, some w193, some w1843, none, none, none, none, none, none,
  none, some w11121, some w24730, some w25278, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w11142, some w2589, none, none, none, none, none, none, none, none,
  none, some w4126
]
private def group14_pathWords9 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 581519971105, 654820287265,
  705825379105, 0, 0, 0, 298089816850, 362514326290, 0, 0, 581519971090,
  654820287250, 705825379090, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 0, 704932054885, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 0, 0, 0, 0, 0, 36344337185,
  40926225185, 44131980065, 0, 0, 0, 0, 0, 0, 0,
  36344337170, 40926225170, 44131980050, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45417121400,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 610765105, 0, 0, 0, 0, 0,
  2271519521, 2557891617, 2844222497, 0, 0, 0, 0, 0, 0,
  0, 2271519506, 2557889074, 2758248754, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2467448440,
  2735883896, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737072009
]⟩

private def group14_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18452388536855, group14_pathWords9, 2, [0, 1, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group14_pathWords9.checked 18452388536855 = true from checked_of_cells (cells := group14_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w15553, none, some w2091, some w152, some w2620, none, none,
  some w26, some w2, some w15536, some w636, none, some w2090, some w151, some w2619, none, none, none, none,
  some w1010, some w2034, none, some w2045, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, none, none, none, none, none, none, some w31, none, some w31519,
  none, some w19890, none, none, none, none, none, none, some w34, some w15623, some w2266, some w3573,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w18352, none, some w292, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w90, none, some w943, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w114,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w23831,
  none, some w894, none, some w3648, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6061, none, some w2383, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group14_pathWords10 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 435036981025, 0, 581519971105, 654820287265,
  705825379105, 0, 0, 251665994770, 298089816850, 371390129170, 434886056050, 0, 581519971090,
  654820287250, 705825379090, 0, 0, 0, 0, 371390562595, 435043201555, 0,
  591167648275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 589387868005, 0, 704680396645, 0, 0, 0, 0,
  0, 0, 517983048790, 580378010710, 654748918870, 702637282390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 27792745490, 0,
  36344996626, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946711638, 0, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1699386130,
  0, 2271559986, 0, 2736019058, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2301760598, 0, 2838631510, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group14_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18452388594191, group14_pathWords10, 2, [1, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group14_pathWords10.checked 18452388594191 = true from checked_of_cells (cells := group14_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w4400, some w15553, none, some w2091, some w152, some w2620, none, none,
  none, some w2, none, none, none, some w2090, some w151, some w2619, none, none, none, none,
  some w195, some w2034, none, some w2045, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, none, none, none, none, none, none, some w4, none, none,
  none, some w3327, none, none, none, none, none, none, some w5, some w15623, some w2266, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, none, none, none, none, none, some w290,
  some w18816, some w41, none, none, none, none, none, none, none, some w292, some w1201, some w5292,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w29452, none, none,
  none, none, none, none, none, none, none, none, none, some w23354, none, none,
  none, none, none, some w751, some w193, some w25255, none, none, none, none, none, none,
  none, some w7793, some w24565, some w1760, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1991, some w427, none, none, none, none, none, none, none, none,
  none, some w25256
]
private def group14_pathWords11 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390129185, 435036981025, 0, 581519971105, 654820287265,
  705825379105, 0, 0, 0, 298089816850, 0, 0, 0, 581519971090,
  654820287250, 705825379090, 0, 0, 0, 0, 371390562835, 435043201555, 0,
  591167648275, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 704932054885, 0, 0, 0, 0,
  0, 0, 517982987350, 580378010710, 654748918870, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 0, 0, 0, 0, 0, 36344996641,
  39632332577, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  36344996626, 40926267954, 44114086194, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44114059577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 660949553, 0, 0, 0, 0, 0,
  2271560241, 2557891617, 2757128753, 0, 0, 0, 0, 0, 0,
  0, 2271562290, 2477020786, 2844222786, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2468632184,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2757128761
]⟩

private def group14_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18452388594199, group14_pathWords11, 2, [0, 1, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group14_pathWords11.checked 18452388594199 = true from checked_of_cells (cells := group14_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w4400, some w1927, none, some w1752, some w152, some w2620, none, none,
  none, some w2, none, some w1926, none, some w1751, some w151, some w2619, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w2265,
  none, some w3327, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, none, none, none, none, none, some w290,
  some w3167, some w1469, none, none, none, none, none, none, none, some w292, some w3290, some w5292,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, some w8377, none, none,
  none, none, none, some w24264, some w6408, some w5507, none, none, none, none, none, none,
  none, some w7793, some w24875, some w8445, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w10051, some w427, none, none, none, none, none, none, none, none,
  none, some w11197
]
private def group14_pathWords12 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390129185, 435043201825, 0, 591167648545, 654820287265,
  705825379105, 0, 0, 0, 298089816850, 0, 435043201810, 0, 591167648530,
  654820287250, 705825379090, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591164159845, 0, 704932054885, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 0, 0, 0, 0, 0, 36344996641,
  41411834657, 45423678497, 0, 0, 0, 0, 0, 0, 0,
  36344996626, 41411834642, 44114086194, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 615089969, 0, 0, 0, 0, 0,
  2268701729, 2474005537, 2757128993, 0, 0, 0, 0, 0, 0,
  0, 2271562290, 2588239666, 2757128978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2588021624,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2753640329
]⟩

private def group14_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18452388659735, group14_pathWords12, 2, [0, 1, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group14_pathWords12.checked 18452388659735 = true from checked_of_cells (cells := group14_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w4400, some w84, none, some w2091, some w152, some w2620, none, none,
  none, some w2, none, some w83, none, some w2090, some w151, some w2619, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  none, some w3327, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, none, none, none, none, none, some w290,
  some w79, some w41, none, none, none, none, none, none, none, some w292, some w1201, some w5292,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, some w1813, none, none,
  none, none, none, some w24276, some w7805, some w25281, none, none, none, none, none, none,
  none, some w24275, some w10036, some w25280, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1867, some w2435, none, none, none, none, none, none, none, none,
  none, some w1842
]
private def group14_pathWords13 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390129185, 434991899425, 0, 581519971105, 654820287265,
  705825379105, 0, 0, 0, 298089816850, 0, 434991899410, 0, 581519971090,
  654820287250, 705825379090, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 704932054885, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 0, 0, 0, 0, 0, 36344996641,
  40926265905, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  36344996626, 40926267954, 44114086194, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 611883569, 0, 0, 0, 0, 0,
  2269811489, 2557780769, 2759365409, 0, 0, 0, 0, 0, 0,
  0, 2269811474, 2557780754, 2759365394, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911864,
  2838570104, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735884169
]⟩

private def group14_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18452388790807, group14_pathWords13, 2, [0, 1, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group14_pathWords13.checked 18452388790807 = true from checked_of_cells (cells := group14_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w4400, some w30599, none, some w2091, some w152, some w2620, none, none,
  none, some w2, none, none, none, some w2090, some w151, some w2619, none, none, none, none,
  some w195, some w2552, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  none, some w3327, none, none, none, none, none, none, some w5, some w185, none, some w32649,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, none, none, none, none, none, some w18599,
  some w4602, some w29466, none, none, none, none, none, none, none, some w18598, some w5030, some w29465,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w355, some w1771,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, some w7759, none, none,
  none, none, none, some w12565, some w193, some w1671, none, none, none, none, none, none,
  none, some w17511, some w24717, some w25271, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w7799, some w2018, none, none, none, none, none, none, none, none,
  none, some w4125
]
private def group14_pathWords14 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390129185, 435814638625, 0, 581519971105, 654820287265,
  705825379105, 0, 0, 0, 298089816850, 0, 0, 0, 581519971090,
  654820287250, 705825379090, 0, 0, 0, 0, 371390562835, 435815072275, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 704932054885, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 704932054870, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 0, 0, 0, 0, 0, 36327559969,
  40925176609, 44115202849, 0, 0, 0, 0, 0, 0, 0,
  36327559954, 40925176594, 44115202834, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45417121144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609716529, 0, 0, 0, 0, 0,
  2270470945, 2557891617, 2844218401, 0, 0, 0, 0, 0, 0,
  0, 2270470930, 2557823538, 2757200178, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2467448184,
  2735883640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067913
]⟩

private def group14_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18452389052951, group14_pathWords14, 2, [0, 1, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group14_pathWords14.checked 18452389052951 = true from checked_of_cells (cells := group14_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w30101, some w1, some w3, some w4400, none, some w19545, some w2091, some w152, some w2620, none, none,
  none, some w2, none, none, none, some w2090, some w151, some w2619, none, none, none, none,
  some w195, none, some w4024, none, some w3725, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w659, none, none, none, none, none, some w4, none, none,
  none, some w3327, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w3879, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w19896, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w8497, some w3833, some w290,
  some w5036, some w41, none, none, some w17, some w121, some w15, none, some w3661, some w292, some w1201, some w5292,
  none, none, none, none, some w1024, some w554, some w6120, none, some w16, some w5044, none, none,
  none, none, some w156, some w22, none, none, some w1345, some w326, none, none, none, none,
  none, some w191, some w21, none, some w282, some w1603, none, none, none, none, none, none,
  some w222, some w23, some w5564, some w6177, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w19138, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w751, none, some w11198, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group14_pathWords15 : PathTable 10 := ⟨#[
  0, 173783951665, 251665994785, 298089816865, 371390129185, 0, 508226148385, 581519971105, 654820287265,
  705825379105, 0, 0, 0, 298089816850, 0, 0, 0, 581519971090,
  654820287250, 705825379090, 0, 0, 0, 0, 371390562835, 0, 508226535955,
  0, 662589374995, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 704932054885, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 653392495975, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 705825349945,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792745505, 31764157217, 36344996641,
  41411835937, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 31764157202,
  36344996626, 40926267954, 44114086194, 0, 0, 0, 0, 23211910179, 27793179155,
  31764158499, 0, 40926265875, 44114084371, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 39479440980, 43774408276, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40837030998, 44058253430, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44114084409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560241, 0, 2757130273, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group14_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18452392722967, group14_pathWords15, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group14_pathWords15.checked 18452392722967 = true from checked_of_cells (cells := group14_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w4400, none, some w2180, some w2091, some w2228, some w2620, none, none,
  none, some w2, none, none, some w2179, some w2090, some w2227, some w2619, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  some w2366, some w3327, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, none, none, none, none, none, some w290,
  some w1298, some w3296, none, none, none, none, none, none, none, some w292, some w5037, some w3295,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, some w1812, none, none,
  none, none, none, some w751, some w193, some w25261, none, none, none, none, none, none,
  none, some w7793, some w24564, some w17826, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1991, some w427, none, none, none, none, none, none, none, none,
  none, some w25262
]
private def group14_pathWords16 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390129185, 0, 508226536225, 581519971105, 662589375265,
  705825379105, 0, 0, 0, 298089816850, 0, 0, 508226536210, 581519971090,
  662589375250, 705825379090, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662533539685, 704932054885, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 0, 0, 0, 0, 0, 36344996641,
  39601984545, 44114084641, 0, 0, 0, 0, 0, 0, 0,
  36344996626, 41411835954, 44114084626, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609646641, 0, 0, 0, 0, 0,
  2271560241, 2557891617, 2757130289, 0, 0, 0, 0, 0, 0,
  0, 2271562290, 2475124034, 2757130290, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2468632184,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2757130297
]⟩

private def group14_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18452396917271, group14_pathWords16, 2, [0, 1, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group14_pathWords16.checked 18452396917271 = true from checked_of_cells (cells := group14_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w19415, none, some w132, some w2091, some w152, some w2620, none, none,
  none, some w2, some w19414, none, some w131, some w2090, some w151, some w2619, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  some w196, some w1425, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w2805, some w15033, some w1108, some w290,
  some w79, some w41, none, none, some w17, some w121, some w2884, some w15032, some w1157, some w292, some w1201, some w5292,
  none, none, none, none, some w1024, some w554, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, none, none, none, none, none, none,
  none, some w191, some w21, none, some w3065, some w734, none, none, none, none, none, none,
  some w222, some w23, some w882, some w4181, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1106, none, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w9142
]
private def group14_pathWords17 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371385340705, 0, 508224447265, 581519971105, 654820287265,
  705825379105, 0, 0, 0, 298089816850, 371385340690, 0, 508224447250, 581519971090,
  654820287250, 705825379090, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 726673950565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211582241, 27787957025, 31764026145, 36344996641,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211582226, 27787957010, 31764026130,
  36344996626, 40926267954, 44114086194, 0, 0, 0, 0, 23211910179, 27793179155,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 39479183205, 43774150501, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390590070, 45417121910, 0, 0,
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

private def group14_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18452405305879, group14_pathWords17, 3, [0, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group14_pathWords17.checked 18452405305879 = true from checked_of_cells (cells := group14_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w4400, some w19498, some w30936, some w2091, some w152, some w2620, none, none,
  none, some w2, none, some w19497, none, some w2090, some w151, some w2619, none, none, none, none,
  some w195, none, some w2511, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, none, none, none, none, none, none, some w4, none, none,
  none, some w3327, none, none, none, none, none, none, some w5, none, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, none, some w32648, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, none, none, none, none, none, some w290,
  some w79, some w41, none, none, none, none, none, none, none, some w292, some w1201, some w5292,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, some w2958, none, none,
  none, none, none, some w24230, some w7803, some w25274, none, none, none, none, none, none,
  none, some w24229, some w11150, some w25273, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3811, some w5508, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group14_pathWords18 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390129185, 444617888545, 508292211745, 581519971105, 654820287265,
  705825379105, 0, 0, 0, 298089816850, 0, 444617888530, 0, 581519971090,
  654820287250, 705825379090, 0, 0, 0, 0, 371390562835, 0, 508292645395,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 704932054885, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 704932054375, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 0, 0, 0, 0, 0, 36344996641,
  40926265905, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  36344996626, 40926267954, 44114086194, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609786417, 0, 0, 0, 0, 0,
  2236257057, 2555683617, 2757268257, 0, 0, 0, 0, 0, 0,
  0, 2236257042, 2555683602, 2757268242, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911832,
  2838570072, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group14_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18452422083095, group14_pathWords18, 2, [0, 1, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group14_pathWords18.checked 18452422083095 = true from checked_of_cells (cells := group14_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w4400, none, some w19576, some w2091, some w152, some w2620, none, none,
  none, some w2, none, none, some w19575, some w2090, some w151, some w2619, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, none,
  none, some w3327, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w1594, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3661, some w18572, some w3848, some w29462,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w348, some w1648,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3260, some w17503, some w24698, some w25266, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2244, some w2205, some w351, none, none, none, none, none, none,
  none, none, some w6065, some w2245, none, none, none, none, none, none, none, none,
  none, some w2164
]
private def group14_pathWords19 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390129185, 0, 517095461665, 581519971105, 654820287265,
  705825379105, 0, 0, 0, 298089816850, 0, 0, 517095461650, 581519971090,
  654820287250, 705825379090, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 704932054885, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 726673938055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 31764157202,
  36059124498, 40908399378, 44114154258, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45417121128,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1985258258, 2253693714, 2556774962, 2757134642, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2301773159, 2467448167, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 2467448168,
  2735883624, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067657
]⟩

private def group14_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18452455637527, group14_pathWords19, 2, [1, 6, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group14_pathWords19.checked 18452455637527 = true from checked_of_cells (cells := group14_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w1774, some w1, some w3, some w4400, none, none, some w2091, some w152, some w2620, none, none,
  none, some w2, none, none, none, some w2090, some w151, some w2619, none, none, none, none,
  some w195, none, none, some w1956, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, none, none,
  none, some w3327, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w8497, some w3833, some w290,
  some w79, some w41, none, none, some w17, some w121, some w15, none, some w3661, some w292, some w1201, some w5292,
  none, none, none, some w134, some w1024, some w554, some w2808, some w4791, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, none, some w474, none, none, none, none,
  none, some w191, some w21, none, none, some w588, none, none, none, none, none, none,
  some w222, some w23, none, some w6177, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1223,
  none, some w12682, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group14_pathWords20 : PathTable 10 := ⟨#[
  0, 178365221425, 251665994785, 298089816865, 371390129185, 0, 0, 581519971105, 654820287265,
  705825379105, 0, 0, 0, 298089816850, 0, 0, 0, 581519971090,
  654820287250, 705825379090, 0, 0, 0, 0, 371390562835, 0, 0,
  581519970835, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 704932054885, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792745505, 31764157217, 36344996641,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 31764157202,
  36344996626, 40926267954, 44114086194, 0, 0, 0, 18630611475, 23211910179, 27793179155,
  31764156947, 36344998179, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 44058253430, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271560211, 0, 2757130387, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group14_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18452925399575, group14_pathWords20, 3, [2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group14_pathWords20.checked 18452925399575 = true from checked_of_cells (cells := group14_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w30089, some w1, some w3, some w1713, some w4842, none, some w70, some w152, some w11, none, none,
  none, some w2, some w1712, none, none, some w69, some w151, none, none, none, none, some w3301,
  some w195, some w3560, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w2558, some w3881, some w4432, none, none, none, none, none, some w30733, none, none,
  none, some w178, none, none, none, none, none, none, some w31095, none, none, some w2848,
  none, none, none, none, none, none, none, some w31534, none, none, none, none,
  none, none, none, none, none, none, some w31798, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w5239, some w14, some w3396, some w320, some w290,
  some w79, some w41, none, none, some w17, some w51, some w15, some w3395, some w328, some w292, some w1201, none,
  none, none, none, some w3651, some w280, some w554, some w5821, some w6477, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w5825, some w11487, some w7421, none, none, none, none,
  none, some w146, some w27356, none, none, some w1168, none, none, none, none, none, none,
  some w159, some w27959, none, some w918, none, none, none, none, none, none, none, some w200,
  some w28366, some w7969, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12476
]
private def group14_pathWords21 : PathTable 10 := ⟨#[
  0, 160650840625, 251665994785, 298089816865, 371390194465, 444690879025, 0, 581519909665, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 371390194450, 0, 0, 581519909650,
  654820287250, 0, 0, 0, 0, 320385470995, 371390562835, 444690878995, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 581517261460, 654820119460, 700387326100, 0, 0, 0, 0, 0,
  444684972325, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517889790550, 0, 0, 700387203190, 0, 0, 0,
  0, 0, 0, 0, 589655254375, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 638391047800, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 20024091937, 23211909921, 27792810785, 31764095777, 36344996641,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27792810770, 31764095762,
  36344996626, 40926267954, 0, 0, 0, 0, 19737760275, 23211885075, 27793179155,
  32374018579, 36344842659, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36344838804, 40926258084, 43794200724, 0, 0, 0, 0,
  0, 27793174821, 32368111909, 0, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32373936726, 36853453398, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 39899440487, 43774200199, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1233610019
]⟩

private def group14_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18453462270615, group14_pathWords21, 3, [2, 3]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group14_pathWords21.checked 18453462270615 = true from checked_of_cells (cells := group14_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w1488, some w1, some w1235, some w1713, some w1262, none, some w70, some w152, some w19902, none, none,
  none, some w1234, some w1712, some w1261, none, some w69, some w151, some w19901, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w1471, none, none,
  none, some w178, none, none, none, none, none, none, some w1492, none, none, none,
  none, none, none, none, none, none, none, some w1493, none, none, none, none,
  none, none, none, none, none, none, some w1530, some w1665, none, none, none, none,
  none, none, none, none, none, some w1563, none, none, none, none, none, none,
  none, none, none, none, none, some w2877, some w4136, some w2804, some w14, some w3154, some w1976, some w290,
  some w79, some w141, none, none, some w17, some w2879, some w15, some w3271, some w1975, some w292, some w1201, some w142,
  none, none, none, none, some w280, some w554, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, some w162, some w365, none, none, none, none,
  none, some w3394, some w2445, none, none, some w1168, none, none, none, none, none, none,
  some w3835, some w2602, none, some w918, none, none, none, none, none, none, none, some w3667,
  some w2345, some w3415, none, none, none, none, none, none, none, none, some w4169, some w2347,
  none, none, none, none, none, none, none, none, none, some w4621, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w10022, none, some w2437, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w14783
]
private def group14_pathWords22 : PathTable 10 := ⟨#[
  0, 157463045425, 251665994785, 320385471265, 371390194465, 444690879265, 0, 581519909665, 654820287265,
  706932527905, 0, 0, 0, 320385471250, 371390194450, 444690879250, 0, 581519909650,
  654820287250, 706932527890, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690866485, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517984097110, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591164159335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662533527160, 726958036600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 704931784585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9823544625, 14335644705, 19737760545, 23211909921, 27792790305, 32374018849, 36344996641,
  40926265905, 45507564321, 0, 0, 15729124674, 19737760530, 23211909906, 27792790290, 32374018834,
  36344996626, 40926267954, 45507564306, 0, 0, 0, 0, 23211885075, 27793179155,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27792777525, 32374006069, 0, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32367579990, 36947759958, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36844942695, 41408345447, 45434877287, 0,
  0, 0, 0, 0, 0, 0, 0, 39763269240, 44058236536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44060469129, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2309247777, 0, 2844222769, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2753779320
]⟩

private def group14_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18453462270743, group14_pathWords22, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group14_pathWords22.checked 18453462270743 = true from checked_of_cells (cells := group14_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1713, none, some w4027, some w70, some w152, some w11, none, none,
  none, some w2, some w1712, none, none, some w69, some w151, none, none, none, none, none,
  some w195, none, some w3082, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, none, none, none, none, none, none, some w4, some w31096, some w931,
  some w3089, some w1458, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w1278, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w26051, none, some w14, none, some w320, none,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w280, none, some w3279, none, none, some w29481, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w21, none, none, some w7976, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w10328, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23455, none,
  some w3645, none, some w1814, none, none, some w25284, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w23730, none, some w6852, none,
  none, some w14816, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1139, none, none, some w1896, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group14_pathWords23 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390194465, 0, 517984313905, 581519909665, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 371390194450, 0, 0, 581519909650,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 517984313875,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517889790565, 581466040645, 654816918085, 700388444485, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700388297095, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15646357025, 0, 23211909921, 0, 31764095777, 0,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 23211885075, 0,
  32367796755, 0, 0, 44183282195, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373936709, 0, 0, 43795319109, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 43795171719, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 982799905, 0, 1450742817, 0, 1985258273,
  0, 0, 2761455137, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1450742819,
  0, 2023375379, 0, 0, 2839896595, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333, 0, 0, 2844222021, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group14_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18453462272535, group14_pathWords23, 2, [0, 2, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group14_pathWords23.checked 18453462272535 = true from checked_of_cells (cells := group14_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3555, none, some w2361, some w70, some w152, some w11, none, none,
  none, some w2, some w3554, none, some w2360, some w69, some w151, none, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w4643, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4560, some w6089, some w2881, some w1597, some w3396, some w1444, some w2983,
  some w7397, some w19147, none, none, some w17, some w2880, some w1616, some w3395, some w1465, some w2982, some w1201, some w19146,
  none, none, none, none, some w280, some w554, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, none, some w165, none, none, none, none,
  none, some w87, some w21, some w6140, some w160, some w475, none, none, none, none, none, none,
  some w5007, some w23, none, some w918, none, none, none, none, none, none, none, some w5021,
  some w35, none, none, none, none, none, none, none, none, none, some w6504, some w1999,
  none, none, none, none, none, none, none, none, none, some w6524, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3645, none, none, none, none, some w1993, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6870
]
private def group14_pathWords24 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 363621475105, 0, 517984314145, 581519909665, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 363621475090, 0, 517984314130, 581519909650,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517984097125, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9841440305, 14621975585, 20024091425, 22708445985, 27792810785, 32367797025, 36947976993,
  40926159905, 44183282465, 0, 0, 15729124674, 20024091410, 22708445970, 27792810770, 32367797010,
  36947976978, 40926267954, 44183282450, 0, 0, 0, 0, 23211885075, 27793179155,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947759973, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32374006070, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36947759975, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41408345720, 45434877560,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44058240905, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450742817, 0, 0,
  0, 0, 2839896865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2741471557
]⟩

private def group14_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18453462274583, group14_pathWords24, 3, [0, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group14_pathWords24.checked 18453462274583 = true from checked_of_cells (cells := group14_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w1713, some w2689, none, some w70, some w152, none, none, none,
  some w26, some w2, some w1712, some w636, none, some w69, some w151, some w50, none, none, none, none,
  some w1010, some w2034, none, some w2045, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, none, none, none, none, none, none, some w31, none, some w19667,
  none, some w825, none, none, none, none, none, none, some w34, some w2309, some w2266, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w3094, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3395, none, some w292, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w90, none, some w943, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w114,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3376,
  none, some w894, none, some w3648, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1866, none, some w25544, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6425
]
private def group14_pathWords25 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 371390194465, 435043201585, 0, 581519909665, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390194450, 434886056050, 0, 581519909650,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562595, 435043201555, 0,
  591167648275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 589655254885, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 580378072150, 654748918870, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700389414040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 27792810770, 0,
  36344996626, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946711638, 0, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1699324690,
  0, 2271559986, 0, 2736019058, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2267223126, 0, 2839622262, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839622264
]⟩

private def group14_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18453462336015, group14_pathWords25, 2, [1, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group14_pathWords25.checked 18453462336015 = true from checked_of_cells (cells := group14_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1713, some w2689, none, some w70, some w152, some w11, none, none,
  none, some w2, some w1712, none, none, some w69, some w151, none, none, none, none, none,
  some w195, some w2034, none, some w2045, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, none, none, none, none, none, none, some w4, none, some w19667,
  none, some w178, none, none, none, none, none, none, some w5, some w2309, some w2266, some w3731,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w3094, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3396, none, some w290,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w23, none, some w5582, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w37,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1917, none, some w5493, none, some w5791, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140, none, some w2206, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group14_pathWords26 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390194465, 435043201585, 0, 581519909665, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 371390194450, 0, 0, 581519909650,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 435043201555, 0,
  591167648275, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 589655254885, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 580378072150, 654748918870, 700389561430, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700389414040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 27792810785, 0, 36344996641,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946650198, 0, 43796436054, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699324705, 0,
  2303026977, 0, 2839897889, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262, 0, 2844206166, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group14_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18453462336023, group14_pathWords26, 2, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group14_pathWords26.checked 18453462336023 = true from checked_of_cells (cells := group14_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1713, some w19475, none, some w70, some w152, some w11, none, none,
  none, some w2, some w1712, some w19474, none, some w69, some w151, none, none, none, none, none,
  some w195, some w2552, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, some w185, none, some w2230,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w18225, some w3396, some w320, some w290,
  some w4602, some w41, none, none, some w17, some w273, some w18224, some w3395, some w328, some w292, some w5030, none,
  none, none, none, none, some w280, some w2595, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, none, none, some w1168, none, none, none, none, none, none,
  some w96, some w23, some w1250, some w4013, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4312, none, none, none, some w1671, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3960
]
private def group14_pathWords27 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390194465, 435814703905, 0, 581519909665, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 371390194450, 435814703890, 0, 581519909650,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 435815072275, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 700386477910, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23497843489, 27792810785, 31764095777, 36344996641,
  40925176609, 45507564577, 0, 0, 15729124674, 18648507154, 23497843474, 27792810770, 31764095762,
  36344996626, 40925176594, 0, 0, 0, 0, 0, 23211885075, 27238416915,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390589302, 43793352534, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1733600033, 0,
  0, 0, 2844218401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2735883638
]⟩

private def group14_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18453462794775, group14_pathWords27, 3, [0, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group14_pathWords27.checked 18453462794775 = true from checked_of_cells (cells := group14_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w597, some w1, some w3, some w1713, none, some w5612, some w70, some w152, some w11, none, none,
  none, some w2, some w1712, none, none, some w69, some w151, none, none, none, none, none,
  some w195, none, some w4024, none, some w3725, some w0, none, none, none, none, some w7, none,
  none, none, some w62, none, none, none, none, none, none, some w4, none, none,
  some w31799, some w178, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w3879, some w1279, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w306, none, none, none, none, none, none,
  none, none, none, none, none, some w5516, some w4766, some w139, some w14, some w3396, some w320, some w290,
  some w5036, some w41, none, none, some w17, some w51, some w15, some w3395, some w328, some w292, some w1201, none,
  none, none, none, none, some w280, some w554, some w2289, none, some w16, some w5044, none, none,
  none, none, some w73, some w22, none, none, some w584, some w326, none, none, none, none,
  none, some w87, some w21, none, some w282, some w1168, none, none, none, none, none, none,
  some w96, some w23, some w5564, some w4009, none, none, none, none, none, none, none, some w115,
  some w35, some w8607, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w2301, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1814, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group14_pathWords28 : PathTable 10 := ⟨#[
  0, 173783947825, 251665994785, 298089816865, 371390194465, 0, 508226535985, 581519909665, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 371390194450, 0, 0, 581519909650,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 508226535955,
  0, 662589374995, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 638391060325, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 653392495975, 700390655335, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700390532425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10861496881, 15642032161, 18630613553, 23211909921, 27792810785, 31764095777, 36344996641,
  41411835937, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27792810770, 31764095762,
  36344996626, 40926267954, 0, 0, 0, 0, 0, 23211885075, 27793179155,
  31764087315, 0, 40926265875, 44114084371, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41390606181, 43793352549, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40837030998, 43774415958, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43797529959, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43797407049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985258273,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group14_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18453466464791, group14_pathWords28, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group14_pathWords28.checked 18453466464791 = true from checked_of_cells (cells := group14_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1713, none, some w2180, some w70, some w2228, some w616, none, none,
  none, some w2, some w1712, none, some w2179, some w69, some w2227, some w615, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  some w2366, some w1331, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w3829, some w1995, some w290,
  some w1980, some w3296, none, none, some w17, some w51, some w15, some w3828, some w2119, some w292, some w1997, some w3295,
  none, none, none, none, some w280, some w554, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, none, some w4170, some w4826, none, none, none, none, none, none,
  some w96, some w23, some w6158, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17306, none,
  none, none, some w24582, some w17826, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w17615, some w1194, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4553
]
private def group14_pathWords29 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390194465, 0, 508226536225, 581519909665, 662589375265,
  727013884705, 0, 0, 0, 298089816850, 371390194450, 0, 508226536210, 581519909650,
  662589375250, 727013884690, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662533539685, 726958049125, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27190199073, 31764087585, 36344996641,
  39819117345, 44114084641, 0, 0, 15729124674, 18630613554, 23211909906, 27190199058, 31764087570,
  36344996626, 39819117330, 44114084626, 0, 0, 0, 0, 23211885075, 27793179155,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 39763281765, 44058249061, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41408346230, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1420395282, 0,
  0, 0, 2488694834, 2757130290, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2485356389, 2843939397, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2743559497
]⟩

private def group14_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18453470659095, group14_pathWords29, 3, [1, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group14_pathWords29.checked 18453470659095 = true from checked_of_cells (cells := group14_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1713, some w299, some w15586, some w70, some w152, some w11, none, none,
  none, some w2, some w1712, some w298, some w15585, some w69, some w151, none, none, none, none, none,
  some w195, none, some w2511, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, none, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, none, some w888, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w3059, some w320, some w290,
  some w79, some w41, none, none, some w17, some w51, some w15, some w3151, some w328, some w292, some w1201, none,
  none, none, none, none, some w280, some w3391, some w2599, none, some w16, some w92, none, none,
  none, none, some w73, some w406, some w956, none, none, none, none, none, none, none,
  none, some w87, some w21, none, none, some w1168, none, none, none, none, none, none,
  some w96, some w23, some w1710, some w5579, none, none, none, none, none, none, none, some w115,
  some w35, some w10327, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1814, none, none, some w3267, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group14_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390194465, 444617827105, 508292277025, 581519909665, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 371390194450, 444617827090, 508292277010, 581519909650,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 508292645395,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386477415, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27788616481, 31764095777, 36344996641,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27788616466, 31764095762,
  36344996626, 40926267954, 0, 0, 0, 0, 0, 23211885075, 27256308243,
  31768265235, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391773814, 43774154838, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793352039, 0,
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

private def group14_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18453495824919, group14_pathWords30, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group14_pathWords30.checked 18453495824919 = true from checked_of_cells (cells := group14_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1713, none, some w2038, some w70, some w152, some w11, none, none,
  none, some w2, some w1712, none, some w2037, some w69, some w151, none, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, none,
  none, some w178, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w26500, some w3396, some w3399, some w290,
  some w3849, some w41, none, none, some w17, some w349, some w26499, some w3395, some w3664, some w292, some w3848, none,
  none, none, none, none, some w280, some w554, some w5255, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, none, none, none, none, none, none,
  none, some w671, some w21, none, none, some w1168, none, none, none, none, none, none,
  some w96, some w23, none, some w918, none, none, none, none, none, none, none, some w115,
  some w35, some w5286, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1814, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group14_pathWords31 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390194465, 0, 517095400225, 581519909665, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 371390194450, 0, 517095400210, 581519909650,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23229408033, 27792810785, 32318464801, 36344996641,
  40908399393, 45507564577, 0, 0, 15729124674, 18631729938, 23229408018, 27792810770, 32318464786,
  36344996626, 40908399378, 0, 0, 0, 0, 0, 23211885075, 27793179155,
  31819710995, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 0, 0, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774154855, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985258273,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group14_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18453529379351, group14_pathWords31, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group14_pathWords31.checked 18453529379351 = true from checked_of_cells (cells := group14_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w2004, none, some w4030, some w152, some w11, none, none,
  none, some w2, none, some w2003, none, none, some w151, none, none, none, none, some w3301,
  some w195, some w3560, none, some w2401, none, some w0, none, none, none, none, some w7, some w109,
  none, some w172, some w3881, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w5239, some w14, some w6115, some w4349, some w290,
  some w79, some w41, none, none, some w17, some w51, some w15, some w9239, some w4348, some w292, some w1201, none,
  none, none, none, some w5240, some w1024, some w368, some w4784, some w7912, some w16, some w176, none, none,
  none, none, some w73, some w22, some w622, some w1284, some w11487, none, none, none, none, none,
  none, some w146, some w21, none, none, none, none, none, none, none, none, none,
  some w159, some w23, none, some w3170, none, none, none, none, none, none, none, some w200,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w10019, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w5500
]
private def group14_pathWords32 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 444685656865, 0, 581525193265, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 444685656850, 0, 0,
  654820287250, 0, 0, 0, 0, 320385470995, 371390562835, 444690878995, 0,
  581525193235, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 581525188900, 654820119460, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 20024091937, 23211909921, 27793179937, 32368796449, 36344996641,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27792853554, 32368796434,
  36344996626, 40926267954, 0, 0, 0, 0, 20024091939, 23211910179, 27792851475,
  31769379347, 36345324579, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 31769375012, 36345324324, 40926258084, 0, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 43774220406, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2304025377, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586990200
]⟩

private def group14_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18455609754263, group14_pathWords32, 3, [0, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group14_pathWords32.checked 18455609754263 = true from checked_of_cells (cells := group14_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells33 : List (Option (WordWitness 10)) := [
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
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, some w7797, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230
]
private def group14_pathWords33 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 2309170772, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671
]⟩

private def group14_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18455609756183, group14_pathWords33, 3, [3, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group14_pathWords33.checked 18455609756183 = true from checked_of_cells (cells := group14_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3555, some w2004, some w2361, some w4029, some w152, some w32668, none, none,
  none, some w2, some w3554, some w2003, some w2360, none, some w151, some w32667, none, none, none, none,
  some w195, none, none, some w2401, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, none, none, none, none, none, none, some w4, some w4643, some w31386,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, some w32644, none, none,
  none, none, none, none, none, none, some w8, some w2928, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4559, none, none, none, some w1233, some w4349, none,
  none, some w41, none, none, none, none, none, some w9239, some w4348, none, none, some w29470,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w4584, none, none, some w1377, none, none, none, none, none, none, none, none,
  none, some w4386, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23341, none, none,
  none, some w149, some w12551, none, none, some w244, none, none, none, none, none, some w312,
  some w24131, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w17465, none, none, some w9174, none, none, none, none,
  none, none, none, none, none, some w11215
]
private def group14_pathWords34 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 363621475105, 444685656865, 517984314145, 581492626465, 654820287265,
  705876681505, 0, 0, 0, 298089816850, 363621475090, 444685656850, 517984314130, 0,
  654820287250, 705876681490, 0, 0, 0, 0, 371390562835, 0, 0,
  581525193235, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517984097125, 581482728085, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 704931846535, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727260935800, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9757554225, 0, 0, 0, 27792851505, 32368796449, 0,
  0, 45507564577, 0, 0, 0, 0, 0, 27792853554, 32368796434,
  0, 0, 44117292594, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32368763190, 0, 0, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45453808487, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 615077425, 0, 0, 0, 1737073441, 2023056161,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 1737073426,
  2023056146, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023047734, 0, 0, 2840863030, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2840863591
]⟩

private def group14_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18455609758231, group14_pathWords34, 2, [0, 1, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group14_pathWords34.checked 18455609758231 = true from checked_of_cells (cells := group14_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w2004, none, some w2561, some w152, none, none, none,
  some w26, some w2, some w769, some w2003, none, some w6202, some w151, some w50, none, none, none, none,
  some w1010, some w2034, none, some w2045, none, some w56, none, none, none, none, some w27, some w19477,
  none, some w689, none, none, none, none, none, none, none, some w31, none, some w6566,
  none, none, none, none, none, none, none, none, some w34, some w31313, some w2266, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w32638, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1689, none, some w292, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w90, none, some w943, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w5871,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, some w14651, none, some w3648, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1866, none, some w14764, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7824
]
private def group14_pathWords35 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444685656865, 0, 591167648305, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 444685656850, 0, 581525193010,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562595, 435043201555, 0,
  591167648275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 436349309860,
  0, 581525189140, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591163238245, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 580409141590, 654748918870, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 704695985560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 27792851250, 0,
  36344996626, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946711638, 0, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45453750904,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 2304025362, 0, 2736019058, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2267223126, 0, 2737277270, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2840859256
]⟩

private def group14_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18455609819663, group14_pathWords35, 2, [1, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group14_pathWords35.checked 18455609819663 = true from checked_of_cells (cells := group14_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w2004, none, some w4030, some w152, some w11, none, none,
  none, some w2, none, some w2003, none, none, some w151, none, none, none, none, none,
  some w195, some w2034, none, some w2401, none, some w0, none, none, none, none, some w7, some w19477,
  none, some w172, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w31544, some w2266, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w25847, some w26048, some w26322, some w14, some w3974, some w4349, some w290,
  some w79, some w41, none, none, some w17, some w51, some w15, some w9239, some w4348, some w292, some w1201, none,
  none, none, none, some w26321, some w3145, some w368, some w4784, some w7912, some w16, some w29469, none, none,
  none, none, some w73, some w22, some w622, some w1284, some w343, some w7417, none, none, none, none,
  none, some w87, some w21, some w284, some w4366, none, none, none, none, none, none, none,
  some w96, some w23, some w8573, some w6171, none, none, none, none, none, none, none, some w27973,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w28383, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, none, none, some w25277, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2206
]
private def group14_pathWords36 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 444685656865, 0, 581525193265, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 444685656850, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 435043201555, 0,
  581525193235, 0, 728121033235, 0, 0, 0, 0, 371390558500, 436349309860,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 589830492790, 654748918870, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10612984369, 15642232609, 20020884017, 23211909921, 27190200097, 32368796449, 36344996641,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27792853554, 32368796434,
  36344996626, 40926267954, 0, 0, 0, 0, 20020883987, 22726341139, 27792851475,
  31769379347, 36345324579, 40926265875, 44117291539, 0, 0, 0, 0, 23211909924,
  27793174820, 31769375012, 36345324324, 41390601812, 43774347604, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 40921807429, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40921965654, 43774347606, 0, 0,
  0, 0, 0, 0, 0, 36864405799, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 40074678904, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  0, 0, 2757330721, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844206166
]⟩

private def group14_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18455609819671, group14_pathWords36, 3, [0, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group14_pathWords36.checked 18455609819671 = true from checked_of_cells (cells := group14_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w1927, none, some w1752, some w152, some w11, none, none,
  none, some w2, none, some w1926, none, some w1751, some w151, none, none, none, none, none,
  some w195, none, none, some w2401, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, none, none, none, none, none, none, some w4, none, some w2265,
  none, none, none, none, none, none, none, none, some w5, some w31324, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w32646, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w25816, some w25996, some w18158, some w2250, some w6111, some w4349, some w290,
  some w3167, some w19143, none, none, some w17, some w18157, some w2331, some w7323, some w4348, some w292, some w3290, some w19142,
  none, none, none, none, some w1024, some w368, some w4784, some w7912, some w16, some w92, none, none,
  none, none, some w73, some w3392, some w622, some w2812, none, some w2901, none, none, none, none,
  none, some w87, some w21, some w6935, some w5853, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w140, some w2681,
  none, none, none, none, none, none, none, none, none, some w29421, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17621, some w7826, none, none, none, none, none, none, none, none,
  none, some w25247
]
private def group14_pathWords37 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 435043201825, 0, 591167648545, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 435043201810, 0, 591167648530,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  581525193235, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591164159845, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 580645071190, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 704931915160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9841239857, 14870488097, 20020884257, 22726341409, 27710280737, 32368796449, 36344996641,
  41411834657, 44117291809, 0, 0, 15729124674, 20020884242, 22726341394, 27190200114, 32368796434,
  36344996626, 41411834642, 44117291794, 0, 0, 0, 0, 23211910179, 27792851475,
  31769379347, 36345324579, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27271835940, 31769375012, 36866306340, 0, 45456240932, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947769189, 41408345957, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45453808504,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44058244697, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2504135544,
  2840863608, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2753787481
]⟩

private def group14_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18455609885207, group14_pathWords37, 3, [7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group14_pathWords37.checked 18455609885207 = true from checked_of_cells (cells := group14_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w2004, none, some w31550, some w152, some w11, none, none,
  none, some w2, none, some w2003, none, some w31549, some w151, none, none, none, none, none,
  some w195, none, none, some w2401, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w4409, none, some w3729,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w4864, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w6088, some w6091, some w4771, some w26564, some w4573, some w4349, some w290,
  some w28388, some w41, none, none, some w17, some w4770, some w26563, some w4997, some w4348, some w292, some w28387, none,
  none, none, none, none, some w1024, some w368, some w4784, some w5832, some w16, some w5592, none, none,
  none, none, some w73, some w22, some w622, some w1284, none, none, none, none, none, none,
  none, some w87, some w21, some w1066, some w896, some w7967, none, none, none, none, none, none,
  some w96, some w23, none, some w7420, none, none, none, none, none, none, none, some w115,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w5285, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w10019, none, some w12713, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group14_pathWords38 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 444685656865, 0, 589861004065, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 444685656850, 0, 589861004050,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  581525193235, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 580929169750, 0, 700386347350, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386338200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9787775537, 15725917217, 19165455137, 24032617249, 27721835297, 32368796449, 36344996641,
  40105190177, 45507564577, 0, 0, 15729124674, 19165455122, 24032617234, 27721835282, 32368796434,
  36344996626, 40105190162, 0, 0, 0, 0, 0, 23211910179, 27792851475,
  31769379347, 36866310675, 40926265875, 45456245267, 0, 0, 0, 0, 23211909924,
  27793174820, 31769375012, 36345324324, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 41390589797, 43774146709, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43793221974, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774146137, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2304025377, 0, 2841015329, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group14_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18455610016279, group14_pathWords38, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group14_pathWords38.checked 18455610016279 = true from checked_of_cells (cells := group14_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w2004, none, some w4030, some w152, some w11, none, none,
  none, some w2, none, some w2003, none, none, some w151, none, none, none, none, none,
  some w195, some w2552, none, some w2401, none, some w0, none, none, none, none, some w7, some w155,
  none, some w172, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w4349, some w290,
  some w4602, some w41, none, none, some w17, some w273, some w15, some w303, some w4348, some w292, some w5030, none,
  none, none, none, none, some w5526, some w368, some w4784, some w27710, some w16, some w333, none, none,
  none, none, some w432, some w3975, some w622, some w4591, none, none, none, none, none, none,
  none, some w87, some w21, none, none, none, none, none, none, none, none, none,
  some w96, some w23, some w1250, some w1377, none, none, none, none, none, none, none, some w286,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4312, none, none, none, some w1671, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3960
]
private def group14_pathWords39 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 444685656865, 0, 581525193265, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 444685656850, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 435815072275, 0,
  581525193235, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 32368796449, 36344996641,
  40925176609, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 32368796434,
  36344996626, 40925176594, 0, 0, 0, 0, 0, 23498211859, 27792851475,
  31769379347, 36332782099, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27742843172, 31769375012, 36332777764, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390589302, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1733600033, 0,
  0, 0, 2844218401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2735883638
]⟩

private def group14_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18455610278423, group14_pathWords39, 3, [0, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group14_pathWords39.checked 18455610278423 = true from checked_of_cells (cells := group14_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w2004, some w5612, some w4030, some w152, some w11, none, none,
  none, some w2, none, some w2003, none, none, some w151, none, none, none, none, some w30264,
  some w195, none, some w4024, some w2401, some w3725, some w0, none, none, none, none, some w7, some w4192,
  some w30942, some w172, some w62, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w31807, some w301,
  none, none, none, none, none, none, none, some w6, some w3879, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4766, none, none, none, some w4349, some w290,
  some w5036, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4784, some w7912, some w16, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23432, none,
  none, none, some w1814, some w10019, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w10006, some w1223,
  some w24594, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17493, some w1307, none, none, none, none, none, none, none,
  none, none, some w24589
]
private def group14_pathWords40 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 444685656865, 508226535985, 581525193265, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 444685656850, 0, 0,
  654820287250, 0, 0, 0, 0, 320334168595, 371390562835, 0, 508226535955,
  581525193235, 662589374995, 728121033235, 0, 0, 0, 0, 371390558500, 444563958100,
  508307837860, 581525188900, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 641194862710, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 653392495975, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15642032161, 0, 0, 0, 32368796449, 36344996641,
  41411835937, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  31769379347, 36345324579, 40926265875, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 977639457, 0, 0, 0, 1985258273,
  2304025377, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2023047699, 2271560211, 2506588691, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2184856935, 2586985831, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2504667432
]⟩

private def group14_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18455613948439, group14_pathWords40, 2, [0, 2, 6, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group14_pathWords40.checked 18455613948439 = true from checked_of_cells (cells := group14_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells41 : List (Option (WordWitness 10)) := [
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
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2657, none, none, some w1308, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group14_pathWords41 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2016486486, 0, 0, 2843944022, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group14_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18455618142743, group14_pathWords41, 3, [5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group14_pathWords41.checked 18455618142743 = true from checked_of_cells (cells := group14_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w2004, some w3870, some w4030, some w152, some w11, none, none,
  none, some w2, none, some w2003, none, none, some w151, none, none, none, none, none,
  some w195, some w30722, some w2511, some w2401, none, some w0, none, none, none, none, some w7, some w2400,
  some w112, some w172, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w3059, some w4349, some w290,
  some w79, some w41, none, none, some w17, some w51, some w15, some w3151, some w4348, some w292, some w1201, none,
  none, none, none, none, some w1024, some w368, some w4784, some w7912, some w16, some w92, none, none,
  none, none, some w73, some w406, some w622, some w1284, none, none, none, none, none, none,
  none, some w87, some w21, none, none, none, none, none, none, none, none, none,
  some w96, some w23, some w1710, some w1069, none, none, none, none, none, none, none, some w115,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1411, none, none, some w7803, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612
]
private def group14_pathWords42 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 444685656865, 508292645425, 581525193265, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 444685656850, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 444623110675, 508292645395,
  581525193235, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444623106340,
  508292641060, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27788616481, 32368796449, 36344996641,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27788616466, 32368796434,
  36344996626, 40926267954, 0, 0, 0, 0, 0, 23211910179, 27792851475,
  31769379347, 36345324579, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31769375012, 36345324324, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391773814, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1703519009, 0,
  0, 2555683617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830
]⟩

private def group14_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18455643308567, group14_pathWords42, 3, [0, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group14_pathWords42.checked 18455643308567 = true from checked_of_cells (cells := group14_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w2004, some w30964, some w4030, some w152, some w11, none, none,
  none, some w2, none, some w2003, some w30963, none, some w151, none, none, none, none, none,
  some w195, none, some w31059, some w2401, none, some w0, none, none, none, none, some w7, none,
  some w3430, some w172, none, none, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, some w247, some w3728, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w26968, some w3399, some w290,
  some w3849, some w41, none, none, some w17, some w349, some w15, some w26967, some w3664, some w292, some w3848, none,
  none, none, none, none, some w4991, some w368, some w5254, some w27627, some w16, some w392, none, none,
  none, none, some w510, some w22, some w622, some w6129, none, none, none, none, none, none,
  none, some w671, some w21, none, none, none, none, none, none, none, none, none,
  some w96, some w23, none, some w1377, none, none, none, none, none, none, none, some w115,
  some w35, some w8605, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1814, none, none, some w1918, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group14_pathWords43 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 444685656865, 509110166305, 581525193265, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 444685656850, 509110166290, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 517100683795,
  581525193235, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517100679460, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386220135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 28073829153, 32318464801, 36344996641,
  40908399393, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 28073829138, 32318464786,
  36344996626, 40908399378, 0, 0, 0, 0, 0, 23229776403, 27792851475,
  31819383315, 36064346643, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31769375012, 36064342308, 0, 0, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793094759, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985258273,
  0, 0, 2844152865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group14_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18455676862999, group14_pathWords43, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group14_pathWords43.checked 18455676862999 = true from checked_of_cells (cells := group14_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w4400, some w2004, none, some w2091, some w152, some w2620, none, none,
  none, some w2, none, some w2003, none, some w2090, some w151, some w2619, none, none, none, none,
  some w195, none, none, some w2401, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, none, none, none, none, none, none, some w4, none, none,
  none, some w3327, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w8497, some w3833, some w290,
  some w79, some w41, none, none, some w17, some w121, some w15, some w9239, some w3661, some w292, some w1201, some w5292,
  none, none, none, none, some w1024, some w368, some w4784, some w7912, some w16, some w92, none, none,
  none, none, some w156, some w22, some w622, some w2336, none, none, none, none, none, none,
  none, some w191, some w21, none, none, some w8612, none, none, none, none, none, none,
  some w222, some w23, none, some w6177, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1106, some w17359, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3511
]
private def group14_pathWords44 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390129185, 444685656865, 0, 581519971105, 654820287265,
  705825379105, 0, 0, 0, 298089816850, 0, 444685656850, 0, 581519971090,
  654820287250, 705825379090, 0, 0, 0, 0, 371390562835, 0, 0,
  581525193235, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 704932054885, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792745505, 31764157217, 36344996641,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 27792853554, 31764157202,
  36344996626, 40926267954, 44114086194, 0, 0, 0, 0, 23211910179, 27792851475,
  31769379347, 36345324579, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 31769375012, 36345295140, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 0, 44060739429, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 44058253430, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450742561, 1699386145, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737044549
]⟩

private def group14_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18456683495959, group14_pathWords44, 3, [0, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group14_pathWords44.checked 18456683495959 = true from checked_of_cells (cells := group14_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, none, some w2089, none, some w152, some w11, none, none,
  some w26, some w2, some w769, none, some w2088, none, some w151, some w50, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w846,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w1764, some w1297, some w290,
  some w79, some w41, none, none, some w17, some w51, some w15, some w2076, some w1846, some w292, some w124, some w88,
  none, none, none, none, some w1598, some w554, some w297, some w5016, some w16, some w93, none, none,
  none, none, some w201, some w82, none, some w1272, none, none, none, none, none, none,
  none, some w239, some w1402, some w2978, none, none, none, none, none, none, none, none,
  some w232, some w90, none, none, none, none, none, none, none, none, none, some w268,
  some w113, some w3548, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3805, none, some w14525, none,
  none, none, none, none, none, none, none, none, some w14526
]
private def group14_pathWords45 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 0, 517918204705, 0, 654820287265,
  728121033265, 0, 0, 251665994770, 298089816850, 371390562610, 0, 517918204690, 0,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27793179185, 32369885745, 36344996641,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793178930, 32369885490,
  36344996626, 40926265650, 45507564562, 0, 0, 0, 0, 23211910163, 27793179155,
  32369885715, 36349559315, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36349555220, 0, 0, 0, 0, 0, 0,
  0, 27793174853, 31837069637, 36349555013, 0, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43776305543, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 982930450, 0, 1452949810, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1452950035
]⟩

private def group14_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18459904721439, group14_pathWords45, 3, [1, 2, 4]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group14_pathWords45.checked 18459904721439 = true from checked_of_cells (cells := group14_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w4842, some w2089, some w31443, some w152, some w11, none, none,
  none, some w2, none, none, some w2088, none, some w151, none, none, none, none, some w3301,
  some w195, some w3560, none, some w31442, none, some w0, none, none, none, none, some w7, some w109,
  some w31110, some w1039, some w3881, none, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w213, some w5239, some w14, none, none, some w290,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5240, some w1024, none, none, some w5016, none, none, none, none,
  none, none, some w73, none, none, some w503, none, none, none, none, none, none,
  none, none, none, some w1819, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4531, some w955,
  some w14527, none, none, some w1296, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w23612, some w14526, none, none, some w1223,
  none, none, none, none, none, none, some w2586, none, none, some w4972, none, none,
  none, none, none, none, none, none, none, some w8415
]
private def group14_pathWords46 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 444690879025, 517918204705, 581592961585, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517918204690, 0,
  654820287250, 0, 0, 0, 0, 320385470995, 371390562835, 444690878995, 0,
  581592961555, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517918036900, 581592879700, 654820119460, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124641, 20024091937, 23211909921, 0, 0, 36344996641,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 20024091939, 23211910179, 0,
  0, 36349559315, 0, 0, 0, 0, 0, 0, 23211909924,
  0, 0, 36349554980, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 36349554981, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 982930465, 1164550945, 1452950065, 0, 0,
  2271847201, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1251365395, 1452950035,
  0, 0, 2271560211, 0, 0, 0, 0, 0, 0,
  1452945700, 0, 0, 2271847204, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2271847205
]⟩

private def group14_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18459904721559, group14_pathWords46, 2, [0, 2, 3, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group14_pathWords46.checked 18459904721559 = true from checked_of_cells (cells := group14_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, none, some w2089, none, some w152, some w11, none, none,
  none, some w2, none, none, some w2088, none, some w151, none, none, none, none, none,
  some w195, none, some w3082, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, none, none, none, none, none, none, some w4, some w31103, some w68,
  some w3089, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6445, some w14, some w1764, some w5262, some w290,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w10188, some w292, some w1201, none,
  none, none, none, some w4139, some w1024, some w554, some w297, some w5016, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w503, some w6940, none, none, none, none, none,
  none, some w87, some w532, some w1188, some w6492, none, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1747, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4540, some w631, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230
]
private def group14_pathWords47 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 0, 517918204705, 0, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517918204690, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 517984313875,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517914835525, 581592879685, 654816918085, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 20024091185, 23211909921, 27793179185, 32374019617, 36344996641,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32369887794,
  36344996626, 40926267954, 0, 0, 0, 0, 20024091155, 23211910179, 27793179155,
  32369885715, 36349559315, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36349554980, 40926057380, 0, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 40926067269, 0, 0, 0, 0,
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
  0, 0, 0, 1989816901, 2309165637, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671
]⟩

private def group14_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18459904723479, group14_pathWords47, 3, [4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group14_pathWords47.checked 18459904723479 = true from checked_of_cells (cells := group14_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3555, none, some w2361, none, some w152, some w11, none, none,
  none, some w2, some w3554, none, some w2360, none, some w151, none, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w4643, some w68,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4560, some w6089, some w2881, some w14, some w1764, some w27369, some w2983,
  some w7397, some w41, none, none, some w17, some w2880, some w15, none, some w4585, some w2982, some w1201, none,
  none, none, none, none, some w1024, some w554, some w297, some w5016, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w503, none, some w165, none, none, none, none,
  none, some w87, some w2078, some w1188, some w160, some w475, none, none, none, none, none, none,
  some w5007, some w23, none, none, none, none, none, none, none, none, none, some w5021,
  some w35, some w29419, none, none, none, none, none, none, none, none, some w6504, some w37,
  none, none, none, none, none, none, none, none, none, some w6524, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w10007, some w2429, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17580
]
private def group14_pathWords48 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 363621475105, 0, 517984314145, 0, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 363621475090, 0, 517984314130, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517984097125, 581592879685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9841440305, 14621975585, 20024091425, 23211909921, 27793179185, 32369779745, 36947976993,
  40926159905, 45507564577, 0, 0, 15729124674, 20024091410, 23211909906, 0, 32374019634,
  36947976978, 40926267954, 0, 0, 0, 0, 0, 23211910179, 27793179155,
  32369885715, 36349559315, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36349554980, 0, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32369742405, 36349555269, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32374006070, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36947759975, 41390589287, 44058241415, 0,
  0, 0, 0, 0, 0, 0, 0, 41408345720, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44058240905, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023109189, 2271416901, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309235559
]⟩

private def group14_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18459904725527, group14_pathWords48, 3, [4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group14_pathWords48.checked 18459904725527 = true from checked_of_cells (cells := group14_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w2089, none, some w152, some w11, none, none,
  none, some w2, some w136, none, some w2088, none, some w151, none, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w1764, some w27372, some w290,
  some w4605, some w41, none, none, some w17, some w359, some w15, none, some w27371, some w292, some w4604, none,
  none, none, none, none, some w1024, some w554, some w297, some w5016, some w16, some w445, none, none,
  none, none, some w73, some w22, none, some w503, none, none, none, none, none, none,
  none, some w87, some w532, some w1188, none, none, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, some w4618, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, some w2798, none, none,
  some w3509, none, some w1814, none, none, none, none, none, none, none, some w7772, none,
  some w3260, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4540
]
private def group14_pathWords49 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517918204705, 0, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 517918204690, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27793179185, 32369845025, 36344996641,
  40926225185, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 32369845010,
  36344996626, 40926225170, 0, 0, 0, 0, 0, 23211910179, 27793179155,
  32369885715, 36349559315, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36349554980, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 43774142855, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609655345, 0, 0, 1416209185, 0, 1985258273,
  0, 0, 0, 0, 0, 0, 0, 1416209170, 0,
  1985258258, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1989816901
]⟩

private def group14_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18459904729623, group14_pathWords49, 3, [0, 1, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group14_pathWords49.checked 18459904729623 = true from checked_of_cells (cells := group14_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w19338, some w30166, some w3, some w30447, some w2689, some w2089, some w2561, some w152, some w32666, none, none,
  some w26, some w2, some w769, some w636, some w2088, some w549, some w151, some w50, none, none, none, none,
  some w1010, some w2034, none, some w2045, none, some w32665, none, none, none, none, some w27, none,
  none, some w97, none, some w2007, none, none, none, none, none, some w31, none, some w846,
  none, some w32639, none, none, none, none, none, none, some w34, none, some w2266, some w506,
  none, none, none, none, none, none, none, some w19671, none, some w1017, none, none,
  none, none, none, none, none, none, some w19742, some w5101, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w292, some w124, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w9336, some w5593,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2243, some w14678, some w3649, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24603, some w1141, none, none, none, none, none, none, none, none,
  none, some w5786
]
private def group14_pathWords50 : PathTable 10 := ⟨#[
  0, 169808841265, 250272646945, 298089816865, 371924810305, 435043201585, 517918204705, 591167648305, 654820287265,
  705827467825, 0, 0, 251665994770, 298089816850, 371390562610, 434886056050, 517918204690, 591146538610,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562595, 435043201555, 0,
  591167648275, 0, 705827467795, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 700389561940, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 704695994725, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654748918870, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 590109880615, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 645665067640, 727548244600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  36344996626, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40353477240, 45471765112,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2271847186, 2522129170, 2841985330, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2522092152,
  2736019064, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866665
]⟩

private def group14_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18459904786959, group14_pathWords50, 2, [1, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group14_pathWords50.checked 18459904786959 = true from checked_of_cells (cells := group14_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w19338, some w1, some w3, some w415, some w2689, some w2089, some w2561, some w152, some w11, none, none,
  none, some w2, none, none, some w2088, none, some w151, none, none, none, none, none,
  some w195, some w2034, none, some w2045, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w2007, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, some w2266, none,
  none, none, none, none, none, none, none, some w19671, none, some w157, none, none,
  none, none, none, none, none, none, some w19742, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4137, some w14, some w3974, some w1297, some w290,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w10188, some w292, some w1201, none,
  none, none, none, some w2743, some w26429, some w554, some w297, some w5016, some w16, some w92, none, none,
  none, none, some w73, some w22, some w4580, some w503, some w343, some w4619, none, none, none, none,
  none, some w87, some w532, some w1188, some w28410, some w5858, none, none, none, none, none, none,
  some w96, some w23, some w8573, none, none, none, none, none, none, none, none, some w27990,
  some w28406, some w1747, none, none, none, none, none, none, none, none, some w28407, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2586, none, none, some w4972, none, none,
  none, none, none, none, none, none, none, some w631
]
private def group14_pathWords51 : PathTable 10 := ⟨#[
  0, 169808841265, 251665994785, 298089816865, 371390562865, 435043201585, 517918204705, 591167648305, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517918204690, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 435043201555, 0,
  591167648275, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 700389561940, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654748918870, 0, 0, 0, 0,
  0, 0, 0, 0, 590109880615, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 645665067640, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18632700465, 23211909921, 27190200097, 32369885745, 36344996641,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32369887794,
  36344996626, 40926267954, 0, 0, 0, 0, 18632700435, 22726210067, 27793179155,
  32369885715, 36349559315, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 30622258772, 36349554980, 41390601812, 43796436564, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 40384936517, 43774347621, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40921965654, 0, 0, 0,
  0, 0, 0, 0, 0, 36881867559, 40354066727, 43793082759, 0,
  0, 0, 0, 0, 0, 0, 0, 40354067064, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452945700, 0, 0, 2271847204, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637
]⟩

private def group14_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18459904786967, group14_pathWords51, 3, [3, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group14_pathWords51.checked 18459904786967 = true from checked_of_cells (cells := group14_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w30449, some w1927, some w2089, some w1752, some w152, some w19900, none, none,
  none, some w2, none, some w1926, some w2088, some w1751, some w151, some w19899, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w68,
  none, some w32647, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w1533, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w3268, none, none, none, none, none, some w290,
  some w3167, some w41, none, none, none, none, none, none, none, some w292, some w3290, some w19140,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w3542, some w4829,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, some w23342, none, none,
  none, none, none, some w1296, some w12599, some w5507, none, none, none, none, none, none,
  none, some w2243, some w14678, some w8445, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w10051, some w427, none, none, none, none, none, none, none, none,
  none, some w2530
]
private def group14_pathWords52 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371924902945, 435043201825, 517918204705, 591167648545, 654820287265,
  705827468065, 0, 0, 0, 298089816850, 0, 435043201810, 517918204690, 591167648530,
  654820287250, 705827468050, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 704931924325, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727548302200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754478385, 0, 0, 0, 0, 0, 36344996641,
  41411834657, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  36344996626, 41411834642, 44114216754, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40353534840, 45471769464,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 615081777, 0, 0, 0, 0, 0,
  2271847201, 2522129185, 2757128993, 0, 0, 0, 0, 0, 0,
  0, 2271847186, 2522129170, 2757128978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2588021624,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883625
]⟩

private def group14_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18459904852503, group14_pathWords52, 2, [0, 1, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group14_pathWords52.checked 18459904852503 = true from checked_of_cells (cells := group14_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells53 : List (Option (WordWitness 10)) := [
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
  some w5207, none, none, none, none, some w4129, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4758
]
private def group14_pathWords53 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 0, 0, 1450484513, 0, 0,
  0, 0, 2841985585, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2735884133
]⟩

private def group14_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18459904983575, group14_pathWords53, 3, [0, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group14_pathWords53.checked 18459904983575 = true from checked_of_cells (cells := group14_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, none, some w2089, none, some w152, some w11, none, none,
  none, some w2, none, none, some w2088, none, some w151, none, none, none, none, none,
  some w195, none, some w4024, none, some w3725, some w0, none, none, none, none, some w7, none,
  some w1607, none, some w62, none, none, none, none, none, none, some w4, some w30980, some w68,
  some w31817, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w3879, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4766, none, none, none, some w5541, none,
  some w5036, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w297, none, some w16, some w5044, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w35, some w1747, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4531, none,
  none, none, some w1814, none, some w12599, some w11198, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17436, none,
  some w4546, some w4321, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2530
]
private def group14_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 0, 517918204705, 0, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517918204690, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 508226535955,
  0, 662589374995, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  515953563220, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 509358455365, 581592879685, 646260537925, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 653392495975, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15642032161, 0, 0, 0, 31764158497, 0,
  41411835937, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  32369885715, 0, 40926265875, 44114084371, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41390589287, 43793082759, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 982930465, 0, 0, 0, 1985258273,
  0, 2522129185, 2757130273, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1989820947, 0, 2557891619, 2841985555, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883625
]⟩

private def group14_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18459908915735, group14_pathWords54, 2, [0, 2, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group14_pathWords54.checked 18459908915735 = true from checked_of_cells (cells := group14_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w30367, none, some w2180, none, some w2228, some w11, none, none,
  none, some w2, some w30366, none, some w2179, none, some w2227, none, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w31019, some w68,
  some w2366, some w194, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w25817, some w26014, some w26324, some w14, some w3829, some w27258, some w290,
  some w28415, some w3296, none, none, some w17, some w26323, some w15, some w3828, some w5542, some w292, some w5037, some w3295,
  none, none, none, none, some w1024, some w554, some w297, some w5016, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w503, none, some w2902, none, none, none, none,
  none, some w87, some w2497, some w1188, some w2503, some w3860, none, none, none, none, none, none,
  some w96, some w23, some w6158, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w2257,
  none, none, none, none, none, none, none, none, none, some w29422, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w17630, some w1194, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2530
]
private def group14_pathWords55 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 363619386145, 0, 508226536225, 0, 662589375265,
  728121033265, 0, 0, 0, 298089816850, 363619386130, 0, 508226536210, 0,
  662589375250, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 516220561765, 581592879685, 662533539685, 727586116165, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9841309745, 15156749345, 20022002465, 23211909921, 27190199073, 31835005985, 36344996641,
  40391386145, 44114084641, 0, 0, 15729124674, 20022002450, 23211909906, 27190199058, 31764158514,
  36344996626, 41411835954, 44114084626, 0, 0, 0, 0, 23211910179, 27793179155,
  32369885715, 36349559315, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36349554980, 0, 45474132260, 0, 0, 0, 0,
  0, 27793175109, 31834968645, 36349555269, 40391348805, 45474132549, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41408346230, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45471768888,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44058249065, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2524459589, 2843939397, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883625
]⟩

private def group14_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18459913110039, group14_pathWords55, 3, [4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group14_pathWords55.checked 18459913110039 = true from checked_of_cells (cells := group14_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, none, some w2089, none, some w152, some w11, none, none,
  none, some w2, none, none, some w2088, none, some w151, none, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w2087, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w1764, some w3399, some w290,
  some w3849, some w41, none, none, some w17, some w349, some w15, none, some w3664, some w292, some w3848, none,
  none, none, none, none, some w4991, some w554, some w297, some w5016, some w16, some w392, none, none,
  none, none, some w510, some w22, some w3665, some w503, none, none, none, none, none, none,
  none, some w671, some w532, some w4587, none, none, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1814, none, some w12599, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group14_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 0, 517918204705, 0, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517918204690, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517168370245, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27793179185, 32318464801, 36344996641,
  40908399393, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 32318464786,
  36344996626, 40908399378, 0, 0, 0, 0, 0, 23229776403, 27793179155,
  32369885715, 36349559315, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 32323023140, 36349554980, 0, 0, 0, 0, 0, 0,
  0, 28078969413, 31837065797, 36132033093, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985258273,
  0, 2522129185, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group14_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18459971830295, group14_pathWords56, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group14_pathWords56.checked 18459971830295 = true from checked_of_cells (cells := group14_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w1774, some w1, some w3, some w415, none, some w2089, some w2559, some w152, some w11, none, none,
  none, some w2, none, none, some w2088, none, some w151, none, none, none, none, none,
  some w195, none, none, some w1956, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w14, some w1764, some w1297, some w290,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w10188, some w292, some w1201, none,
  none, none, none, some w134, some w1024, some w554, some w297, some w5016, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w503, none, some w474, none, none, none, none,
  none, some w87, some w532, some w1188, none, some w588, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1747, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14526, none, none, some w1223,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631
]
private def group14_pathWords57 : PathTable 10 := ⟨#[
  0, 178365221425, 251665994785, 298089816865, 371390562865, 0, 517918204705, 581519970865, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517918204690, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  581519970835, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23211909921, 27793179185, 32369885745, 36344996641,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32369887794,
  36344996626, 40926267954, 0, 0, 0, 0, 18630611475, 23211910179, 27793179155,
  32369885715, 36349559315, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36349554980, 0, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793082759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1452950035,
  0, 0, 2271560211, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637
]⟩

private def group14_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18460441592343, group14_pathWords57, 3, [2, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group14_pathWords57.checked 18460441592343 = true from checked_of_cells (cells := group14_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w4400, none, some w2089, some w2091, some w152, some w2620, none, none,
  none, some w2, none, none, some w2088, some w2090, some w151, some w2619, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w68,
  none, some w3327, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, none, none, none, none, none, some w290,
  some w79, some w41, none, none, none, none, none, none, none, some w292, some w1201, some w5292,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, some w2798, none, none,
  none, none, none, some w1296, some w12599, some w25269, none, none, none, none, none, none,
  none, some w2243, some w14678, some w25268, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1991, some w427, none, none, none, none, none, none, none, none,
  none, some w2530
]
private def group14_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390129185, 0, 517918204705, 581519971105, 654820287265,
  705825379105, 0, 0, 0, 298089816850, 0, 0, 517918204690, 581519971090,
  654820287250, 705825379090, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 704932054885, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 0, 0, 0, 0, 0, 36344996641,
  40926265905, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  36344996626, 40926267954, 44114086194, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609655345, 0, 0, 0, 0, 0,
  2271847201, 2522129185, 2757137185, 0, 0, 0, 0, 0, 0,
  0, 2271847186, 2522129170, 2757137170, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2468632184,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883625
]⟩

private def group14_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18460978463255, group14_pathWords58, 2, [0, 1, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group14_pathWords58.checked 18460978463255 = true from checked_of_cells (cells := group14_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w2004, some w2089, some w31433, some w152, some w11, none, none,
  none, some w2, none, some w2003, some w2088, some w31432, some w151, none, none, none, none, none,
  some w195, none, none, some w2401, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, none, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w3571, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w1233, some w27255, some w290,
  some w79, some w41, none, none, some w17, some w51, some w15, some w9239, some w27254, some w292, some w1201, none,
  none, none, none, none, some w1024, some w368, some w297, some w4159, some w16, some w92, none, none,
  none, none, some w73, some w22, some w622, some w503, none, none, none, none, none, none,
  none, some w87, some w532, some w1188, none, none, none, none, none, none, none, none,
  some w96, some w23, none, some w1377, none, none, none, none, none, none, none, some w115,
  some w35, some w6168, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w14527, none, none, some w10019, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631
]
private def group14_pathWords59 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 444685656865, 517918204705, 581587739425, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 444685656850, 517918204690, 581587739410,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  581525193235, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386219640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27792851505, 31831925537, 36344996641,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27792853554, 31831925522,
  36344996626, 40926267954, 0, 0, 0, 0, 0, 23211910179, 27792851475,
  32369885715, 36349231635, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 31769375012, 36349554980, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138727, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1452950065, 0, 0,
  2304025377, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637
]⟩

private def group14_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18464199688727, group14_pathWords59, 3, [0, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group14_pathWords59.checked 18464199688727 = true from checked_of_cells (cells := group14_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w4842, none, some w2093, some w152, some w11, none, none,
  none, some w2, none, none, none, some w2092, some w151, none, none, none, none, some w3301,
  some w195, some w3560, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w31569, some w3881, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, none, some w369, none, none, none, some w290,
  some w3674, none, none, none, none, some w377, none, none, none, some w292, some w3673, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w10223, some w28428, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w234, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17199, none, some w23615,
  none, none, none, some w1089, some w193, none, none, none, none, some w6838, none, none,
  none, some w7793, some w17635, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2162, some w24624, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w5500
]
private def group14_pathWords60 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 444690879025, 0, 590395777825, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 590395777810,
  654820287250, 0, 0, 0, 0, 320385470995, 371390562835, 444690878995, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 590395610020, 654820119460, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 0, 18630681377, 0, 0, 0, 36344996641,
  40639963937, 0, 0, 0, 0, 18630681362, 0, 0, 0,
  36344996626, 40639963922, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 36400468564, 40639796132, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 627546673, 0, 1251435809, 0, 0, 0,
  2306233377, 2557891617, 0, 0, 0, 0, 1164417586, 0, 0,
  0, 2271562290, 2539997746, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2275029284, 2539987876, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586990200
]⟩

private def group14_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18468494656151, group14_pathWords60, 2, [0, 1, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group14_pathWords60.checked 18468494656151 = true from checked_of_cells (cells := group14_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w1488, some w1, some w1235, some w415, some w1262, none, some w2093, some w152, some w11, none, none,
  none, some w1234, none, some w1261, none, some w2092, some w151, none, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w1471, none, none,
  none, none, none, none, none, none, none, none, some w1492, some w31483, none, none,
  none, none, none, none, none, none, none, some w1493, none, none, none, none,
  none, none, none, none, none, none, some w1530, some w32641, none, none, none, none,
  none, none, none, none, none, some w1563, none, none, none, none, none, none,
  none, none, none, none, none, some w25818, some w488, some w18161, some w14, some w26931, some w1976, some w27841,
  some w3674, some w141, none, none, some w17, some w26325, some w15, some w26930, some w1975, some w27840, some w3673, some w142,
  none, none, none, none, some w6103, some w554, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, some w2500, some w162, some w2507, none, none, none, none,
  none, some w26929, some w2445, some w27839, none, none, none, none, none, none, none, none,
  some w27466, some w2602, none, none, none, none, none, none, none, none, none, some w4167,
  some w2345, none, none, none, none, none, none, none, none, none, some w4376, some w2347,
  none, none, none, none, none, none, none, none, none, some w29415, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w10022, none, some w3134, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w14783
]
private def group14_pathWords61 : PathTable 10 := ⟨#[
  0, 157463045425, 251665994785, 320385471265, 371390562865, 444690879265, 0, 590395777825, 654820287265,
  728121033265, 0, 0, 0, 320385471250, 0, 444690879250, 0, 590395777810,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690866485, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517984097110, 582408606550, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591164159335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662533527160, 704931784600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 704931784585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9841370417, 15728006177, 20022973217, 23211909921, 27810616097, 32374018849, 36400550689,
  40639963937, 45507564321, 0, 0, 15729124674, 20022973202, 23211909906, 27810616082, 32374018834,
  36400550674, 40639963922, 45507564306, 0, 0, 0, 0, 23212999187, 27793179155,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 36899729700, 40926261540, 45489664292, 0, 0, 0, 0,
  0, 27810603317, 32374006069, 36400537909, 0, 0, 0, 0, 0,
  0, 0, 0, 32652792662, 36947759958, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36947768679, 41408345447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41408484984, 44058236536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44058236537, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2309247777, 0, 2843104033, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2753779320
]⟩

private def group14_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18468494656279, group14_pathWords61, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group14_pathWords61.checked 18468494656279 = true from checked_of_cells (cells := group14_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, none, some w4027, some w2093, some w152, some w11, none, none,
  none, some w2, none, none, none, some w2092, some w151, none, none, none, none, none,
  some w195, none, some w3082, some w31485, none, some w0, none, none, none, none, some w7, none,
  some w72, some w1510, none, none, none, none, none, none, none, some w4, none, some w31565,
  some w3089, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w1764, some w5262, some w290,
  some w3674, some w41, none, none, some w17, some w377, some w15, none, none, some w292, some w3673, none,
  none, none, none, some w4139, some w6103, some w554, some w27467, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w2675, some w266, some w6940, none, none, none, none, none,
  none, some w638, some w21, some w649, some w28426, none, none, none, none, none, none, none,
  some w693, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1089, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1966
]
private def group14_pathWords62 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 0, 517984313905, 590395777825, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 590395777810,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 517984313875,
  582408823315, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 582407497300, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 590392408645, 654816918085, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27793179185, 32374019617, 36344996641,
  40639963937, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 0,
  36344996626, 40639963922, 0, 0, 0, 0, 20024091155, 23212999187, 27793179155,
  32653009427, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32651683412, 36946650708, 40926057380, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 40636594757, 0, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2306233377, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586912376
]⟩

private def group14_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18468494658071, group14_pathWords62, 3, [0, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group14_pathWords62.checked 18468494658071 = true from checked_of_cells (cells := group14_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3555, none, some w2361, some w19658, some w152, some w11, none, none,
  none, some w2, some w3554, none, some w2360, some w19657, some w151, none, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w4643, some w31484,
  none, some w18, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4560, none, none, some w26433, none, some w18532, some w2983,
  none, none, none, none, none, none, some w26432, none, some w18531, some w2982, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w21, some w1691, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w5021,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23343, none, none,
  some w2280, none, some w1814, some w1089, none, none, none, none, none, none, some w4309, none,
  some w3260, some w17582, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6058, some w2429, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17580
]
private def group14_pathWords63 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 363621475105, 0, 517984314145, 582408823585, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 363621475090, 0, 517984314130, 582408823570,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517984097125, 582408606565, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9841440305, 0, 0, 22726271777, 0, 32653009697, 36947976993,
  0, 0, 0, 0, 0, 0, 22726271762, 0, 32653009682,
  36947976978, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373936709, 36899590725, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36947759975, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 615085617, 0, 0, 1450812193, 0, 1985258273,
  2306233377, 0, 0, 0, 0, 0, 0, 1450812178, 0,
  1985258258, 2309248562, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2040730181, 2271416901, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309235559
]⟩

private def group14_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18468494660119, group14_pathWords63, 2, [0, 1, 4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group14_pathWords63.checked 18468494660119 = true from checked_of_cells (cells := group14_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch29 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group14_seed0, group14_seed1, group14_seed2, group14_seed3, group14_seed4, group14_seed5, group14_seed6, group14_seed7, group14_seed8, group14_seed9, group14_seed10, group14_seed11, group14_seed12, group14_seed13, group14_seed14, group14_seed15, group14_seed16, group14_seed17, group14_seed18, group14_seed19, group14_seed20, group14_seed21, group14_seed22, group14_seed23, group14_seed24, group14_seed25, group14_seed26, group14_seed27, group14_seed28, group14_seed29, group14_seed30, group14_seed31, group14_seed32, group14_seed33, group14_seed34, group14_seed35, group14_seed36, group14_seed37, group14_seed38, group14_seed39, group14_seed40, group14_seed41, group14_seed42, group14_seed43, group14_seed44, group14_seed45, group14_seed46, group14_seed47, group14_seed48, group14_seed49, group14_seed50, group14_seed51, group14_seed52, group14_seed53, group14_seed54, group14_seed55, group14_seed56, group14_seed57, group14_seed58, group14_seed59, group14_seed60, group14_seed61, group14_seed62, group14_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end
