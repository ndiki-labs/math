module
import all RamseyC11.EightEdgeEars.Part01
import all RamseyC11.CliqueEarChecking

import all RamseyC11.EightEdgeEars.Part02Segment004


section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group9_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w1363, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w490,
  none, none, some w215, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w1318, some w14, some w2747, some w281, some w1375,
  some w2504, some w141, none, none, some w17, some w51, some w15, some w373, none, none, some w267, some w142,
  none, none, none, some w158, some w111, some w2597, some w2671, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w9251, none, some w162, some w365, none, none, none, none,
  none, some w752, some w21, none, some w1160, none, none, none, none, none, none, none,
  some w862, some w23, some w11507, some w192, none, none, none, none, none, none, none, some w1053,
  some w170, some w619, none, none, none, none, none, none, none, none, some w1129, some w37,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w772, some w2070, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2432, some w6865,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w7283
]
private def group9_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 508218218545, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690731860,
  0, 0, 661982312020, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630588961, 23211909921, 27181881393, 32373953569, 36344965681,
  40926263841, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 0,
  0, 41398265154, 45507564306, 0, 0, 0, 18630613539, 23211909651, 27793171539,
  31763638659, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 31762979364, 0, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793170741, 32373936709, 0, 41373894501, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36946650198, 41377151094, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891361, 2843956257, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891364, 2721609300, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2721408905
]⟩

private def group9_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006315287, group9_pathWords0, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group9_pathWords0.checked 18039006315287 = true from checked_of_cells (cells := group9_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, some w3722, none, none, none,
  some w26, some w2, some w730, none, some w5068, none, some w354, some w50, none, none, none, some w25,
  some w1589, none, some w4197, none, some w3319, some w56, none, none, none, none, some w27, none,
  some w401, none, some w215, none, none, none, none, none, none, some w31, none, none,
  some w9483, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w3437, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4982, some w130, some w1318, some w14, none, none, none,
  some w2344, some w5575, none, none, none, some w1540, some w15, some w6901, none, some w913, some w124, some w771,
  none, none, none, some w5518, some w111, some w4773, none, some w881, some w123, some w93, none, none,
  none, none, some w4140, some w82, some w9262, some w1109, some w9349, some w8632, none, none, none, none,
  none, some w4775, some w86, none, some w7960, some w9372, none, none, none, none, none, none,
  some w4582, some w90, some w4365, some w679, none, none, none, none, none, none, none, some w4790,
  some w657, some w1357, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w611, some w5513, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2486
]
private def group9_pathWords1 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 662021039425,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 0, 508216707490, 0,
  662372242450, 728121033010, 0, 0, 0, 298089816595, 361154255395, 0, 508216650115,
  0, 661983160195, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 661982312020, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662021038405, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 653810287975, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11333494081, 15729124673, 18630588961, 23211909921, 0, 0, 0,
  41398265153, 43545748801, 0, 0, 0, 17556871730, 23211909906, 27180370338, 0,
  36344959906, 40926265650, 43896951826, 0, 0, 0, 17556871715, 23211909651, 27180312963,
  0, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211516436,
  27793175060, 32273208916, 36946712148, 41376314900, 45503092308, 0, 0, 0, 0,
  0, 27786879301, 32373940549, 0, 41398264133, 43545747781, 0, 0, 0,
  0, 0, 0, 32273208406, 36946711638, 40863142998, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 35334997351, 40854701415, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2557891603, 2844221731, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736875401
]⟩

private def group9_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006316047, group9_pathWords1, 3, [2, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group9_pathWords1.checked 18039006316047 = true from checked_of_cells (cells := group9_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, none, some w1363, none, some w38, some w11, none, none,
  none, some w2, none, none, some w1117, none, none, none, none, none, none, some w25,
  some w8664, none, some w8038, none, none, some w0, none, none, none, none, some w7, none,
  some w401, none, some w215, none, none, none, none, none, none, some w4, some w30865, none,
  some w8076, some w1177, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w32036, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1318, some w14, none, some w27306, none,
  some w79, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w73, none, some w27148, none, some w9361, none, none, none, none, none,
  none, none, some w21, none, some w1709, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w170, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  some w14518, none, some w6395, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1990, none, some w515, none, some w8428, none,
  none, none, none, none, none, none, some w1139, none, some w4317, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w12603
]
private def group9_pathWords2 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 0, 508218218545, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  0, 0, 0, 0, 0, 298089816595, 361491887635, 0, 517982148115,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 0, 661982312020, 0, 0, 0, 0, 0, 0,
  444690797125, 507133928005, 0, 662372225605, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662034584455, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630588961, 23211909921, 0, 32273220961, 0,
  40926265905, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909924,
  0, 31695870500, 0, 41398264100, 0, 0, 0, 0, 0,
  0, 0, 32373936709, 0, 40925999685, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40853718375, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 1450719777, 0, 1985227313,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450717476, 0, 2023371044, 0, 2557874980, 0, 0, 0, 0,
  0, 0, 0, 2023371333, 0, 2557874757, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553946471
]⟩

private def group9_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006316055, group9_pathWords2, 2, [0, 3, 4, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group9_pathWords2.checked 18039006316055 = true from checked_of_cells (cells := group9_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w4394, none, some w853, none, some w110, some w13, none, none,
  none, some w2, some w4396, none, some w3562, none, none, some w12, none, none, none, some w25,
  none, none, some w3872, none, none, none, none, none, none, none, some w77, none,
  some w401, none, some w215, none, none, none, none, none, none, some w66, some w30864, none,
  some w32015, some w3332, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w32014, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1318, some w14, none, some w8523, none,
  some w80, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w264, none, some w27146, none, some w28664, none, none, none, none, none,
  none, none, some w169, none, some w4806, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w167, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  some w14518, none, some w3130, none, some w2163, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724, none, some w1788, none, some w14694, none,
  none, none, none, none, none, none, some w4542, none, some w8429, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w12603
]
private def group9_pathWords3 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361627223905, 0, 508219136545, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 361760323090, 0, 517983196690, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 517981955395,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517983049300, 0, 661982312020, 0, 0, 0, 0, 0, 0,
  444690731845, 507119240005, 0, 661985395525, 728120763205, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661985248135, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630588961, 23211909921, 0, 32373949793, 0,
  40926266145, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  0, 31694952500, 0, 41374087220, 0, 0, 0, 0, 0,
  0, 0, 32373871429, 0, 40925995845, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 1450719777, 0, 1985231393,
  0, 2557891633, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372, 0, 2023366964, 0, 2557874740, 0, 0, 0, 0,
  0, 0, 0, 2023367493, 0, 2557875013, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553946471
]⟩

private def group9_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006316071, group9_pathWords3, 2, [0, 3, 4, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group9_pathWords3.checked 18039006316071 = true from checked_of_cells (cells := group9_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, some w634, none, some w3722, none, none, none,
  some w26, some w2, some w698, none, some w793, none, some w354, some w50, none, none, none, some w25,
  some w609, none, some w10418, none, some w3319, some w56, none, none, none, none, some w27, none,
  some w72, none, some w215, none, none, none, none, none, none, some w31, some w19535, none,
  some w3091, some w800, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w3437, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4982, some w18056, some w1318, some w14, none, some w18467, some w1067,
  some w18855, some w5875, none, none, none, some w51, some w15, some w6901, none, some w1273, some w124, some w771,
  none, none, none, some w158, some w111, some w4773, none, some w13033, some w123, some w93, none, none,
  none, none, some w4140, some w82, some w18418, some w266, some w4818, some w1451, none, none, none, none,
  none, some w4775, some w86, some w15173, some w1288, some w5042, none, none, none, none, none, none,
  some w4582, some w90, some w4365, some w679, none, none, none, none, none, none, none, some w4790,
  some w657, some w1357, none, none, none, none, none, none, none, none, some w18941, some w114,
  none, none, none, none, none, none, none, none, none, some w19060, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4548, some w2285, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group9_pathWords4 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 517983069505, 0, 662021039425,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 0,
  662372242450, 728121033010, 0, 0, 0, 298089816595, 361086028195, 0, 517982278675,
  0, 661983160195, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 661982312020, 0, 0, 0, 0, 0, 0,
  444690800965, 507520758085, 0, 662372229445, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 653810287975, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11333494081, 15194023233, 18630588961, 23211909921, 0, 32273229121, 36946732353,
  40863163713, 45503112513, 0, 0, 0, 18630613554, 23211909906, 27180370338, 0,
  36946658658, 40926265650, 43896951826, 0, 0, 0, 18630613539, 23211909651, 27180312963,
  0, 36945941523, 40926265635, 45507564563, 0, 0, 0, 0, 23211516436,
  27793175060, 31720047380, 36946650708, 41398264340, 45507552020, 0, 0, 0, 0,
  0, 27786879301, 32373940549, 36342214981, 40926064965, 43896938821, 0, 0, 0,
  0, 0, 0, 32273208406, 36946711638, 40863142998, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 35334997351, 40854701415, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41379250488, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43592717193, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2585871719, 2843939431,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group9_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006317071, group9_pathWords4, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group9_pathWords4.checked 18039006317071 = true from checked_of_cells (cells := group9_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, some w2691, none, some w3722, none, none, none,
  some w26, some w2, some w4016, none, some w422, none, some w354, some w50, none, none, none, some w25,
  some w3077, none, some w2614, none, some w3319, some w56, none, none, none, none, some w27, none,
  some w265, none, some w215, none, none, none, none, none, none, some w31, some w19536, none,
  some w2700, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w3437, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w18021, some w130, some w1318, some w14, none, some w1503, some w4162,
  some w2344, some w5575, none, none, none, some w51, some w15, some w6901, none, some w607, some w124, some w3072,
  none, none, none, some w158, some w111, some w4773, none, some w3994, some w123, some w93, none, none,
  none, none, some w4140, some w82, some w18420, some w1143, some w4369, some w546, none, none, none, none,
  none, some w4775, some w86, some w4354, some w564, some w1274, none, none, none, none, none, none,
  some w4582, some w90, some w4365, some w679, none, none, none, none, none, none, none, some w4790,
  some w657, some w1357, none, none, none, none, none, none, none, none, some w18924, some w114,
  none, none, none, none, none, none, none, none, none, some w19037, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4548, some w936, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4549
]
private def group9_pathWords5 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 517982086465, 0, 662021039425,
  0, 0, 0, 251665994770, 298089816850, 361102805410, 0, 517983327250, 0,
  662372242450, 728121033010, 0, 0, 0, 298089816595, 361090352995, 0, 517981947235,
  0, 661983160195, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517981943380, 0, 661982312020, 0, 0, 0, 0, 0, 0,
  444690800965, 507755766085, 0, 654818550085, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 653810287975, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433895233, 15729124673, 18630588961, 23211909921, 0, 32373957953, 36945749313,
  41398265153, 43545748801, 0, 0, 0, 18630613554, 23211909906, 27180370338, 0,
  36946990098, 40926265650, 45503370258, 0, 0, 0, 18630613539, 23211909651, 27180312963,
  0, 36945610083, 40926265635, 45507564563, 0, 0, 0, 0, 23211516436,
  27793175060, 31734735380, 36945606228, 40926159380, 45507555860, 0, 0, 0, 0,
  0, 27786879301, 32373940549, 36343259461, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32273208406, 36946711638, 40863142998, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 35334997351, 40854701415, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947448, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507868553, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2585871719, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719180681
]⟩

private def group9_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006319119, group9_pathWords5, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group9_pathWords5.checked 18039006319119 = true from checked_of_cells (cells := group9_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, some w137, none, none, none, some w3722, none, none, none,
  some w26, some w2, some w136, none, some w5068, none, some w354, some w50, none, none, none, some w25,
  some w744, none, some w4197, none, some w3319, some w56, none, none, none, none, some w27, none,
  none, none, some w215, none, none, none, none, none, none, some w31, some w833, none,
  some w15680, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w3437, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1478, none, none, none, some w27174, none, some w11531, some w771,
  none, none, none, none, none, none, some w27173, none, some w123, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w28483, some w10357, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w11045, none, none, none,
  some w12537, none, some w398, some w10073, none, none, none, none, none, none, some w5771, none,
  some w611, some w6087, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w24657, some w17935, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w12642
]
private def group9_pathWords6 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 362514326305, 0, 0, 0, 662021039425,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 0, 508216707490, 0,
  662372242450, 728121033010, 0, 0, 0, 298089816595, 362514326035, 0, 508216650115,
  0, 661983160195, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 661982312020, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 0, 661982312005, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 653810287975, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15729124370, 0, 0, 0, 31743773090,
  0, 41398264850, 43896951826, 0, 0, 0, 0, 0, 0,
  31743715715, 0, 40926265635, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40863143015, 45503091815, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 947278866, 0, 0, 0,
  1985221538, 0, 2557891602, 2743559186, 0, 0, 0, 0, 0,
  0, 1985221283, 0, 2557891603, 2844222483, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553418855, 2843939943,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719246217
]⟩

private def group9_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006323215, group9_pathWords6, 2, [1, 2, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group9_pathWords6.checked 18039006323215 = true from checked_of_cells (cells := group9_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w1363, none, some w38, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, some w25,
  some w744, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w215, none, none, none, none, none, none, some w4, some w211, none,
  some w15680, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w2747, some w27176, some w1375,
  some w3681, some w283, none, none, some w17, some w359, some w15, none, none, none, some w267, none,
  none, none, none, some w1463, some w111, none, some w2671, none, some w16, some w445, none, none,
  none, none, some w73, some w22, none, none, some w1587, some w1130, none, none, none, none,
  none, some w87, some w21, some w871, some w18938, some w19036, none, none, none, none, none, none,
  some w321, some w23, none, some w192, none, none, none, none, none, none, none, some w376,
  some w170, some w2000, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  some w2203, none, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1990, none, none, none, some w3133, none,
  none, none, none, none, none, none, none, none, some w6862
]
private def group9_pathWords7 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 508218218545, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 661982312020, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 661982312005, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27181881393, 31745284145, 36344965681,
  41398264865, 43896951841, 0, 0, 15729124674, 18916942610, 23211909906, 0, 0,
  0, 41398265154, 0, 0, 0, 0, 18916942355, 23211909651, 0,
  31763638659, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650213, 41376314949, 43507021381, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 40853718375, 45503030375, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 1416069921, 0, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450717476, 0, 0, 0, 2587391572, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2587391557
]⟩

private def group9_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006323223, group9_pathWords7, 3, [0, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group9_pathWords7.checked 18039006323223 = true from checked_of_cells (cells := group9_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w137, none, some w853, none, some w110, some w13, none, none,
  none, some w2, some w136, none, none, none, none, some w12, none, none, none, some w25,
  some w744, none, none, none, none, none, none, none, none, none, some w77, none,
  none, none, some w215, none, none, none, none, none, none, some w66, some w1405, none,
  some w15680, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2071, some w2439, some w340, some w14, some w1761, some w27178, some w526,
  some w80, some w1275, none, none, some w183, some w359, some w15, none, some w1871, none, some w85, some w1349,
  none, none, none, some w1463, some w111, none, none, none, none, none, none, none,
  none, none, some w264, some w168, none, none, some w1587, some w1130, none, none, none, none,
  none, some w308, some w169, some w4161, some w18938, some w19036, none, none, none, none, none, none,
  some w1847, some w174, none, none, none, none, none, none, none, none, none, some w1979,
  some w167, none, none, none, none, none, none, none, none, none, some w2171, some w161,
  none, none, none, none, none, none, none, none, none, some w2396, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  some w2203, none, none, none, some w4122, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724, none, none, none, some w3133, none,
  none, none, none, none, none, none, none, none, some w6862
]
private def group9_pathWords8 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 362514326305, 0, 508219136545, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 661982312020, 0, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 0, 661982312005, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157105, 14067210785, 18916942625, 23211909921, 27182799393, 31746202145, 36344969761,
  40926266145, 45507560225, 0, 0, 14049315234, 18916942610, 23211909906, 0, 31763696034,
  0, 40926266130, 45507560210, 0, 0, 0, 18916942355, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 0, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945605733, 41376314949, 43507021381, 0, 0, 0,
  0, 0, 0, 32373871430, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605735, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877880, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506755465, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 1416069921, 0, 0,
  0, 2557887265, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372, 0, 0, 0, 2587391572, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2587391557
]⟩

private def group9_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006323239, group9_pathWords8, 3, [0, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group9_pathWords8.checked 18039006323239 = true from checked_of_cells (cells := group9_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1370, some w1363, some w1125, some w38, some w11, none, none,
  none, some w2, none, none, none, some w745, none, some w4213, none, none, none, some w25,
  none, some w4021, none, some w3716, none, some w0, none, none, none, none, some w7, none,
  none, some w311, some w8057, some w2622, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w3442, some w789,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w11746, none, none, none, none, none,
  none, none, none, none, none, some w11757, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1318, some w14, some w2747, none, some w1375,
  some w79, some w283, none, none, some w17, some w51, some w15, none, none, none, some w5840, none,
  none, none, none, some w158, some w111, none, some w2671, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w7899, some w3999, some w5873, none, none, none, none,
  none, some w87, some w21, some w958, some w5572, some w1241, none, none, none, none, none, none,
  some w96, some w23, some w1200, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w11560,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, none, some w193, some w5225, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1386, some w1308, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4757
]
private def group9_pathWords9 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434902833265, 508218218545, 591147587185, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 728048821570, 0, 0, 0, 298089816595, 0, 434910103315, 0,
  591132976915, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 653810300500, 728049481300, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662371902550, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662034608440, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696949085065,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630588961, 23211909921, 27181881393, 0, 36344965681,
  40926265905, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 40854054210, 0, 0, 0, 0, 18630613539, 23211909651, 0,
  31763638659, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 35335009876, 40854713940, 45503051348, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946712421, 41398243909, 45507228229, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40920884310, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43559317816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  0, 2557891617, 2737067633, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2553357398, 2843944022, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2722457481
]⟩

private def group9_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006347799, group9_pathWords9, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group9_pathWords9.checked 18039006347799 = true from checked_of_cells (cells := group9_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w3182, some w853, some w2697, some w110, some w13, none, none,
  none, some w2, none, some w1982, none, some w1880, none, some w12, none, none, none, some w25,
  none, none, none, some w2512, none, none, none, none, none, none, some w77, none,
  none, some w311, some w8057, some w2622, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w8725, some w2406,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w9482, none, none, none, none, none,
  none, none, none, none, none, some w9493, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1318, some w14, some w1761, none, some w526,
  some w80, some w449, none, none, some w183, some w51, some w15, none, some w1871, none, some w85, some w204,
  none, none, none, some w158, some w111, none, none, none, some w4812, none, none, none,
  none, none, some w264, some w168, none, some w7899, some w3999, some w5873, none, none, none, none,
  none, some w308, some w169, some w958, some w11503, some w3691, none, none, none, none, none, none,
  some w336, some w174, some w3164, some w3176, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w9369,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, some w250, some w2163, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14618, some w24764, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1868
]
private def group9_pathWords10 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434918561905, 508219136545, 591131858545, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 434926880530, 0, 591149754130,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  591129961795, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591147398740, 653810300500, 728049481300, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661986489430, 728115590230, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661986366520, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696177214345,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630588961, 23211909921, 27182799393, 0, 36344969761,
  40926266145, 45507564593, 0, 0, 14049315234, 18630613554, 23211909906, 0, 31763696034,
  0, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 41374147907, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 35335009876, 40854713940, 45503051348, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36946712421, 41374155589, 45507224389, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40920822870, 45507228758, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43511075896,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  2271560481, 2557891633, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2200008276, 2585884724, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587121272
]⟩

private def group9_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006347815, group9_pathWords10, 3, [0, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group9_pathWords10.checked 18039006347815 = true from checked_of_cells (cells := group9_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w65, some w30158, some w3, none, none, none, some w499, some w31849, some w3097, none, none,
  some w26, some w2, none, some w636, some w5068, some w549, some w354, some w50, none, none, none, some w25,
  none, some w458, some w4197, some w11717, some w3319, some w56, none, none, none, none, some w27, none,
  none, some w97, some w215, some w814, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w2185, some w506,
  none, none, none, none, none, none, none, some w39, some w3437, some w408, none, none,
  none, none, none, none, none, none, some w32041, none, none, none, none, none,
  none, none, none, none, none, some w32418, none, none, none, none, none, none,
  none, none, none, none, none, some w4982, some w130, some w1318, some w14, none, none, some w27551,
  some w5024, some w5575, none, none, none, some w51, some w15, some w6901, none, some w913, some w124, some w771,
  none, none, none, some w158, some w111, some w4773, none, some w881, some w13124, some w93, none, none,
  none, none, some w4140, some w82, none, some w407, some w1766, some w1951, none, none, none, none,
  none, some w4775, some w86, some w284, some w3289, some w929, none, none, none, none, none, none,
  some w4582, some w90, some w4365, some w679, none, none, none, none, none, none, none, some w4790,
  some w657, some w1357, none, none, none, none, none, none, none, none, some w768, some w29101,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1385, none, none,
  none, some w17757, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3966
]
private def group9_pathWords11 : PathTable 10 := ⟨#[
  0, 153168078145, 243104441665, 298089816865, 0, 0, 0, 591147787585, 653810689345,
  728049870145, 0, 0, 251665994770, 298089816850, 0, 434886056050, 508216707490, 591146538610,
  662372242450, 728121033010, 0, 0, 0, 298089816595, 0, 434884807075, 508216650115,
  591136183315, 661983160195, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 661982312020, 728048498260, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662371963990, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 653810287975, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662085910840, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 697769923465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11333494081, 15729124673, 18630588961, 23211909921, 0, 0, 35335398721,
  40855102785, 43545748801, 0, 0, 0, 18630613554, 23211909906, 27180370338, 0,
  36344959906, 40926265650, 43896951826, 0, 0, 0, 18630613539, 23211909651, 27180312963,
  0, 36344959651, 41380369427, 45507564563, 0, 0, 0, 0, 23211516436,
  27793175060, 0, 36946736724, 40853730900, 45503116884, 0, 0, 0, 0,
  0, 27786879301, 32373940549, 36946650981, 41398247749, 45507293509, 0, 0, 0,
  0, 0, 0, 32273208406, 36946711638, 40863142998, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 35334997351, 40854701415, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43610620216,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1737073171, 0, 0, 0, 2725663763, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2843939926
]⟩

private def group9_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006380559, group9_pathWords11, 3, [2, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group9_pathWords11.checked 18039006380559 = true from checked_of_cells (cells := group9_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w797, some w853, some w721, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  none, some w97, some w215, some w814, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, some w758,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1318, some w14, some w1761, none, some w526,
  some w80, some w449, none, none, some w183, some w51, some w15, some w1550, some w1871, some w1199, some w85, some w204,
  none, none, none, some w158, some w111, none, none, some w2150, none, none, none, none,
  none, none, some w264, some w168, none, some w407, some w1766, some w1951, none, none, none, none,
  none, some w308, some w169, some w284, some w1160, some w1100, none, none, none, none, none, none,
  some w336, some w174, some w1175, some w1875, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w5848, some w161,
  none, none, none, none, none, none, none, none, none, some w6167, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, some w250, some w2163, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w9130, some w8425, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1868
]
private def group9_pathWords12 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434926880545, 508219136545, 591149754145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591146415700, 661982312020, 728048498260, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630588961, 23211909921, 27182799393, 0, 36344969761,
  40926266145, 45507564593, 0, 0, 14049315234, 18630613554, 23211909906, 27182930034, 31763696034,
  36946859634, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 36946011459, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36946736724, 40853730900, 45503116884, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36946650981, 41373894501, 45507285829, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40921805910, 45507294294, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41380369464, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43610620809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  2271560481, 2557891633, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2199025236, 2553443924, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587121272
]⟩

private def group9_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006380583, group9_pathWords12, 3, [0, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group9_pathWords12.checked 18039006380583 = true from checked_of_cells (cells := group9_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w19341, some w166, some w3, none, none, none, some w2402, some w3722, none, none, none,
  some w26, some w2, none, some w3867, some w5068, some w473, some w354, some w3451, none, none, none, some w25,
  none, some w2996, some w4197, some w2560, some w3319, some w56, none, none, none, none, some w27, none,
  none, some w426, some w215, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w2461, some w457,
  none, none, none, none, none, none, none, some w39, some w3437, some w408, none, none,
  none, none, none, none, none, none, some w19780, none, none, none, none, none,
  none, none, none, none, none, some w32374, none, none, none, none, none, none,
  none, none, none, none, none, some w4982, some w130, some w1318, some w14, none, none, some w1902,
  some w4813, some w11617, none, none, none, some w51, some w15, some w6901, none, some w913, some w4601, some w771,
  none, none, none, some w158, some w111, some w4773, none, some w881, some w123, some w93, none, none,
  none, none, some w4140, some w82, none, some w1522, some w1226, some w1130, none, none, none, none,
  none, some w4775, some w86, some w1218, some w3676, some w739, none, none, none, none, none, none,
  some w4582, some w90, some w761, some w679, none, none, none, none, none, none, none, some w4790,
  some w657, some w1357, none, none, none, none, none, none, none, none, some w768, some w19038,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1385, none, none,
  none, some w12640, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3966
]
private def group9_pathWords13 : PathTable 10 := ⟨#[
  0, 182942393665, 217592587585, 298089816865, 0, 0, 0, 591132058945, 662021039425,
  0, 0, 0, 251665994770, 298089816850, 0, 434885855650, 508216707490, 591152960530,
  662372242450, 728055043090, 0, 0, 0, 298089816595, 0, 434885007475, 508216650115,
  591129761395, 661983160195, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591129704020, 661982312020, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654775030870, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 653810287975, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 661983160120, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696125911945,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11333494081, 15729124673, 18630588961, 23211909921, 0, 0, 36947060033,
  41376245057, 45503440193, 0, 0, 0, 18630613554, 23211909906, 27180370338, 0,
  36344959906, 40860275730, 43896951826, 0, 0, 0, 18630613539, 23211909651, 27180312963,
  0, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211516436,
  27793175060, 0, 36945753684, 41373890132, 43507021396, 0, 0, 0, 0,
  0, 27786879301, 32373940549, 36945606501, 40923439429, 45507354949, 0, 0, 0,
  0, 0, 0, 32273208406, 36946711638, 40922911830, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 35334997351, 40854701415, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43507869496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1737073171, 0, 0, 0, 2719241843, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2843939926
]⟩

private def group9_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006446095, group9_pathWords13, 3, [2, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group9_pathWords13.checked 18039006446095 = true from checked_of_cells (cells := group9_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1981, some w1363, some w107, some w38, some w750, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w426, some w215, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1318, some w14, some w2747, none, some w1375,
  some w1482, some w283, none, none, some w17, some w51, some w15, none, none, some w246, some w267, some w2221,
  none, none, none, some w158, some w111, some w2537, some w2671, some w2149, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w1522, some w1226, some w1130, none, none, none, none,
  none, some w87, some w21, some w1218, some w1160, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w6944, some w37,
  none, none, none, none, none, none, none, none, none, some w6955, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, some w5214, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6063, some w14706, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6413
]
private def group9_pathWords14 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434910103345, 508218218545, 591152960545, 662372242465,
  728055043105, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591129704020, 661982312020, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630588961, 23211909921, 27181881393, 0, 36344965681,
  40860275745, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36947060034, 41398265154, 45503440194, 0, 0, 0, 18630613539, 23211909651, 27181881459,
  31763638659, 36945811059, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36945753684, 41373890132, 43507021396, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36945606501, 41373894501, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41377163064, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43559318409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  2205570081, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2309191252, 2586015316, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586072696
]⟩

private def group9_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006446103, group9_pathWords14, 3, [0, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group9_pathWords14.checked 18039006446103 = true from checked_of_cells (cells := group9_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, some w84, none, none, some w3722, none, none, none,
  some w26, some w2, some w30405, some w83, some w5068, none, some w354, some w50, none, none, none, some w25,
  some w30404, some w322, some w4197, none, some w3319, some w56, none, none, none, none, some w27, none,
  none, none, some w215, none, none, none, none, none, none, some w31, none, some w694,
  some w31848, some w4439, none, none, none, none, none, none, some w34, none, some w898, none,
  none, none, none, none, none, none, none, some w39, some w3437, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4982, some w130, some w1318, some w202, some w10141, none, none,
  some w2344, some w5575, none, none, none, some w51, some w203, some w692, none, some w913, some w124, some w771,
  none, none, none, some w158, some w1120, some w1789, none, some w881, some w123, some w93, none, none,
  none, none, some w4140, some w82, none, none, some w1587, some w1130, none, none, none, none,
  none, some w4775, some w86, some w27550, some w6152, some w15482, none, none, none, none, none, none,
  some w4582, some w90, some w4365, some w679, none, none, none, none, none, none, none, some w4790,
  some w657, some w1357, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w11147, some w2069, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w3517
]
private def group9_pathWords15 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 434991899425, 0, 0, 662021039425,
  0, 0, 0, 251665994770, 298089816850, 371314624930, 434991899410, 508216707490, 0,
  662372242450, 728121033010, 0, 0, 0, 298089816595, 371314567555, 434991899155, 508216650115,
  0, 661983160195, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 661982312020, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 653810288485, 728049469285, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 661982311510, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 653810287975, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11333494081, 15729124673, 18630588961, 22675039009, 27186969121, 0, 0,
  41398265153, 43545748801, 0, 0, 0, 18630613554, 22675038994, 27186993714, 0,
  36344959906, 40926265650, 43896951826, 0, 0, 0, 18630613539, 22675038739, 27186993699,
  0, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211516436,
  27793175060, 0, 0, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 27786879301, 32373940549, 35334997861, 41373894469, 45503039333, 0, 0, 0,
  0, 0, 0, 32273208406, 36946711638, 40863142998, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 35334997351, 40854701415, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2553946437, 2843943237, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736867209
]⟩

private def group9_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006577167, group9_pathWords15, 3, [4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group9_pathWords15.checked 18039006577167 = true from checked_of_cells (cells := group9_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w13329, some w1363, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, some w215, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w1474,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w11347, some w1375,
  some w2343, some w283, none, none, some w17, some w273, some w15, some w303, none, none, some w267, none,
  none, none, none, some w1052, some w111, some w1121, some w2671, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, some w1587, some w1130, none, none, none, none,
  none, some w87, some w21, none, some w1160, none, none, none, none, none, none, none,
  some w96, some w23, some w7950, some w192, none, none, none, none, none, none, none, some w286,
  some w170, some w1486, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, some w6395, none, none, some w2487, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2657, none, none, some w1308, none, none, none, none,
  none, none, none, none, none, some w5510
]
private def group9_pathWords16 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 443793709105, 508218218545, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 661982312020, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728048485750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 31476848689, 36344965681,
  41398260769, 43896951841, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  0, 41398265154, 0, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  31763638659, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41373894501, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41373894486, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 40853718375, 45503030359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 1985227313,
  0, 0, 2743555105, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2016486486, 0, 0, 2843944022, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843944023
]⟩

private def group9_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006839319, group9_pathWords16, 3, [0, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group9_pathWords16.checked 18039006839319 = true from checked_of_cells (cells := group9_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w3865, none, some w132, none, some w110, some w13, none, none,
  some w26, some w2, some w824, none, some w131, none, some w228, some w12, none, none, none, some w25,
  some w3557, none, some w921, none, some w227, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  some w650, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, some w245, some w3061, some w526,
  some w80, some w449, none, none, some w183, some w51, some w15, some w258, some w708, some w913, some w85, some w88,
  none, none, none, some w158, some w111, some w1373, some w2020, some w881, some w123, some w93, none, none,
  none, none, some w563, some w82, none, none, none, none, none, none, none, none,
  none, some w675, some w86, none, some w6153, some w1542, none, none, none, none, none, none,
  some w725, some w90, some w1873, none, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w7254, none, none, none,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w8438
]
private def group9_pathWords17 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390554945, 0, 508224447265, 0, 654820260385,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 0, 508224447250, 0,
  654820250530, 728121033490, 0, 0, 0, 298089816595, 371390554435, 0, 508224446995,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 27188110113, 31764027937, 36344969761,
  40926266145, 45507564593, 0, 0, 14049315234, 18630613554, 23211909906, 27188110098, 31764027954,
  36344959906, 40926266130, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27188109843,
  31764027939, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 0, 41373960037, 43789879141, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 41391573110, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1418306067,
  0, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2587133797
]⟩

private def group9_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039014703663, group9_pathWords17, 3, [2, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group9_pathWords17.checked 18039014703663 = true from checked_of_cells (cells := group9_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, some w132, none, none, none, none, none,
  some w26, some w2, none, none, some w131, none, some w228, some w50, none, none, none, some w25,
  none, none, some w921, none, some w227, some w56, none, none, none, none, some w27, some w344,
  some w15574, none, some w10450, none, none, none, none, none, none, some w31, none, none,
  some w650, none, none, none, none, none, none, none, some w34, none, some w8728, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, some w245, some w3061, none,
  none, none, none, none, some w436, some w51, some w15, some w258, some w708, some w913, some w124, some w88,
  none, none, none, some w158, some w111, some w1373, some w2020, some w881, some w123, some w93, none, none,
  none, none, some w563, some w82, some w895, none, some w28660, some w29207, none, none, none, none,
  none, some w400, some w86, none, some w6153, some w1542, none, none, none, none, none, none,
  some w479, some w90, some w1873, some w29205, none, none, none, none, none, none, none, some w662,
  some w113, none, none, none, none, none, none, none, none, none, some w711, some w114,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w23469, none, none, none,
  none, none, some w398, some w1641, none, none, none, none, none, none, none, none,
  some w611, some w2166, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w12656
]
private def group9_pathWords18 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 508224447265, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 508224447250, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 0, 508224446995,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  508168415620, 0, 662265227140, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265219190, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 27188110113, 31764027937, 0,
  0, 0, 0, 0, 15729124626, 18630613554, 23211909906, 27188110098, 31764027954,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27188109843,
  31764027939, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373940564, 0, 41374017412, 43789936516, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 0, 41373960037, 43789879141, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 41391573110, 43789928566, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983057682, 0, 0, 0,
  0, 0, 2557891602, 2844222738, 0, 0, 0, 0, 0,
  0, 0, 0, 2557891603, 2844222739, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736870537
]⟩

private def group9_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039014703695, group9_pathWords18, 3, [1, 2, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 40
  validPaths := (show group9_pathWords18.checked 18039014703695 = true from checked_of_cells (cells := group9_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, none, some w2906, some w8029, none, some w32026, some w13, none, none,
  none, some w10376, none, none, some w30897, none, none, some w12, none, none, none, some w25,
  none, some w2005, some w921, none, some w19781, none, none, none, none, none, some w77, some w8678,
  some w15574, none, some w32020, some w1781, none, none, none, none, none, some w66, none, none,
  some w1910, none, none, none, none, none, none, none, some w74, none, some w32019, none,
  none, none, none, none, none, none, none, some w81, none, some w19965, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4764, some w209, some w1282, some w11319, some w3061, none,
  some w80, some w449, none, none, some w14875, none, none, some w26659, none, none, some w85, some w1132,
  none, none, none, some w158, some w111, some w1373, some w2020, none, none, some w1251, none, none,
  none, none, some w264, some w168, some w12944, none, some w3545, some w3550, none, none, none, none,
  none, some w10157, some w169, none, some w4004, some w2451, none, none, none, none, none, none,
  some w9272, some w174, some w3678, some w29970, none, none, none, none, none, none, none, some w11441,
  some w18858, some w29969, none, none, none, none, none, none, none, none, some w11504, some w161,
  none, none, none, none, none, none, none, none, none, some w11553, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1841, none, none, some w5220, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w17648
]
private def group9_pathWords19 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 444690740305, 508224447025, 0, 662016915025,
  728121033505, 0, 0, 0, 288121915810, 0, 0, 508168538530, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 444690732355, 508224446995,
  0, 661984278595, 0, 0, 0, 0, 0, 371390554420, 444690739540,
  508168415620, 0, 662013568900, 728121020980, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 661982054245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 662013560950, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 728067347815, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13599536721, 18630613537, 23211909681, 27188109873, 31764027937, 0,
  40926266145, 45507564593, 0, 0, 13244008866, 0, 0, 27132201378, 0,
  0, 40926266130, 45507563826, 0, 0, 0, 18630613539, 23211909651, 27188109843,
  31764027939, 0, 0, 45507563811, 0, 0, 0, 0, 23211909684,
  27793170740, 32373879124, 0, 40926253620, 45507563828, 0, 0, 0, 0,
  0, 27793171221, 32373871429, 0, 41376057189, 43506763621, 0, 0, 0,
  0, 0, 0, 32373879126, 36945605718, 41373878390, 45504209238, 0, 0,
  0, 0, 0, 0, 0, 36945728871, 40872580455, 45504206183, 0,
  0, 0, 0, 0, 0, 0, 0, 41375848056, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43538278281, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073204, 0, 0, 2557890868, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2554536278
]⟩

private def group9_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17764136796775, group9_pathWords19, 3, [3, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group9_pathWords19.checked 17764136796775 = true from checked_of_cells (cells := group9_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w132, none, some w2466, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, some w25,
  none, none, some w921, none, none, some w0, none, none, none, none, some w7, some w490,
  some w13338, none, some w13418, some w67, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, some w13417, none,
  none, none, none, none, none, none, none, some w6, none, some w1833, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1090, some w12802, none, none, some w281, none,
  none, some w141, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w158, none, none, some w2020, none, none, some w92, none, none,
  none, none, none, none, some w1322, none, none, some w365, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4626, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17218, some w9974,
  none, none, some w24100, none, none, some w3053, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2063, none, none, some w17470, none,
  none, some w25015, none, none, none, none, none, none, some w515, none, none, some w24988,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group9_pathWords20 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 508224447265, 0, 662320940065,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 508224446995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690731860,
  508199872900, 0, 661982111620, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 661982103670, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728066241895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 14335646241, 19451427361, 0, 0, 32373953569, 0,
  0, 45507564321, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 18630613539, 0, 0,
  31764027939, 0, 0, 45507564579, 0, 0, 0, 0, 0,
  0, 32373871444, 0, 0, 45507564324, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45504148839, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 895976481, 1215714081, 0, 0, 2017802785,
  0, 0, 2844021537, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413347, 0,
  0, 2023367763, 0, 0, 2722657875, 0, 0, 0, 0,
  0, 0, 2023371044, 0, 0, 2721408900, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group9_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039014703895, group9_pathWords20, 2, [0, 2, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group9_pathWords20.checked 18039014703895 = true from checked_of_cells (cells := group9_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, none, some w132, none, some w110, some w13, none, none,
  none, some w2, none, none, some w131, none, none, some w12, none, none, none, some w25,
  none, none, some w921, none, none, none, none, none, none, none, some w77, some w490,
  some w13338, none, some w13418, none, none, none, none, none, none, some w66, none, none,
  some w1910, none, none, none, none, none, none, none, some w74, none, some w13417, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w12802, some w14, some w245, some w3061, some w526,
  some w80, some w141, none, none, some w183, some w51, some w15, some w258, some w708, none, some w85, some w142,
  none, none, none, some w158, some w111, some w1373, some w2020, none, none, none, none, none,
  none, none, some w264, some w168, some w1322, none, some w15318, some w15366, none, none, none, none,
  none, some w752, some w169, none, some w4004, some w2451, none, none, none, none, none, none,
  some w862, some w174, some w3678, some w15365, none, none, none, none, none, none, none, some w1053,
  some w167, none, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724, some w1841, none, none, some w24836, none,
  none, none, none, none, none, some w5486, none, none, some w8438, none, none, none,
  none, none, none, none, none, none, some w1670
]
private def group9_pathWords21 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 0, 508224447265, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 508224446995,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  508199872900, 0, 661982111620, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 661982054245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982103670, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 19451427361, 23211909921, 27188110113, 31764027937, 36344969761,
  40926266145, 45507564321, 0, 0, 14049315234, 18630613554, 23211909906, 27188110098, 31764027954,
  0, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 27188109843,
  31764027939, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373871444, 0, 41376114564, 43506820996, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 0, 41376057189, 43506763621, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 41373878390, 43506813046, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372, 1737073204, 0, 0, 2587191172, 0, 0, 0, 0,
  0, 0, 1737073205, 0, 0, 2587133797, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2585867350
]⟩

private def group9_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039014703911, group9_pathWords21, 3, [3, 4, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group9_pathWords21.checked 18039014703911 = true from checked_of_cells (cells := group9_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, some w132, none, none, none, none, none,
  some w26, some w2, some w730, none, some w131, none, some w228, some w50, none, none, none, some w25,
  some w1589, none, some w921, none, some w227, some w56, none, none, none, none, some w27, none,
  some w401, none, none, none, none, none, none, none, none, some w31, some w19532, none,
  some w11747, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w10451, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w10110, some w1540, some w15, none, some w15072, none, none, none,
  none, none, none, some w5518, some w111, none, some w27154, none, none, none, none, none,
  none, none, some w563, none, some w2890, none, none, none, none, none, none, none,
  none, none, some w86, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2202, some w17278, some w2065, none,
  some w14590, none, none, none, none, none, none, some w23583, some w7254, none, some w17449, none,
  none, none, none, none, none, none, some w23699, none, some w1685, none, none, none,
  none, none, none, none, none, none, some w14605
]
private def group9_pathWords22 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 508224447265, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 0, 508224447250, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361154255395, 0, 508224446995,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 507127699525, 0, 662265296965, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265287815, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15728924178, 17556871730, 23211909906, 0, 31696919090,
  0, 0, 0, 0, 0, 0, 17556871715, 23211909651, 0,
  31696919075, 0, 0, 0, 0, 0, 0, 0, 23211909652,
  0, 32373872212, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070226, 1215697826, 1418306322, 0,
  2017812786, 0, 0, 0, 0, 0, 0, 1215697571, 1418306067,
  0, 2017812771, 0, 0, 0, 0, 0, 0, 0,
  1444063620, 0, 2023371284, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023366981
]⟩

private def group9_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039014704655, group9_pathWords22, 2, [1, 2, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group9_pathWords22.checked 18039014704655 = true from checked_of_cells (cells := group9_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w4394, none, some w132, none, some w110, some w13, none, none,
  none, some w2, some w4396, none, some w131, none, none, some w12, none, none, none, some w25,
  none, none, some w921, none, none, none, none, none, none, none, some w77, none,
  some w401, none, none, none, none, none, none, none, none, some w66, some w19532, none,
  some w4652, some w3332, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w10451, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w12748, none, some w209, some w14, none, some w3061, none,
  none, none, none, none, none, some w6889, some w15, none, some w708, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w264, none, some w2890, none, none, none, none, none, none, none,
  none, none, some w169, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23386, none, some w9966,
  some w2325, none, some w3130, none, none, none, none, none, none, some w17278, some w4307, none,
  some w14590, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724, none, some w1788, none, none, none,
  none, none, none, none, none, none, some w4542
]
private def group9_pathWords23 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361627223905, 0, 508224447265, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 361760323090, 0, 508224447250, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 508224446995,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517983049300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 507127699525, 0, 654815961925, 728120763205, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 662265287815, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9572992353, 0, 18630613537, 23211909921, 0, 31764027937, 0,
  0, 0, 0, 0, 0, 18162939410, 23211909906, 0, 31764027954,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  0, 32373872212, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373871429, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714622305, 0, 1135183713, 1450722081, 0, 1985231393,
  0, 0, 0, 0, 0, 0, 1215697826, 1450722066, 0,
  2017812786, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372, 0, 2023366964, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023367493
]⟩

private def group9_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039014704679, group9_pathWords23, 2, [0, 1, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group9_pathWords23.checked 18039014704679 = true from checked_of_cells (cells := group9_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, some w132, none, none, none, none, none,
  some w26, some w2, some w4016, none, some w131, none, some w228, some w50, none, none, none, some w25,
  some w3077, none, some w921, none, some w227, some w56, none, none, none, none, some w27, none,
  some w265, none, none, none, none, none, none, none, none, some w31, some w10407, none,
  some w2700, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w10446, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w11247, some w10109, some w209, some w14, some w245, some w15098, some w4162,
  some w28497, some w1750, none, none, none, some w51, some w15, some w258, some w7337, some w607, some w9359, some w1749,
  none, none, none, some w158, some w111, some w1373, some w2020, some w3994, some w123, some w93, none, none,
  none, none, some w563, some w82, some w1374, some w1143, some w4369, some w546, none, none, none, none,
  none, some w675, some w86, some w4354, some w564, some w1274, none, none, none, none, none, none,
  some w725, some w90, some w1873, none, none, none, none, none, none, none, none, some w781,
  some w28489, some w11618, none, none, none, none, none, none, none, none, some w11498, some w114,
  none, none, none, none, none, none, none, none, none, some w11546, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4973, some w12604, none, none, none, none, none, none, none,
  none, none, some w24769
]
private def group9_pathWords24 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 508224447265, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361102805410, 0, 508224447250, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361090352995, 0, 508224446995,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517981943380, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 507631016005, 0, 654818550085, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 661982172295, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433956913, 14584158753, 18630613537, 23211909921, 27188110113, 32285014561, 36945749313,
  40874949153, 45504357153, 0, 0, 0, 18630613554, 23211909906, 27188110098, 31736824850,
  36946990098, 41396175890, 45504357138, 0, 0, 0, 18630613539, 23211909651, 27188109843,
  31764027939, 36945610083, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373880404, 36945606228, 40926159380, 45507555860, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36343259461, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 41391573110, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 40870519655, 45504078695, 0,
  0, 0, 0, 0, 0, 0, 0, 41373885768, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506881673, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309100391, 2554405735, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586010952
]⟩

private def group9_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039014707727, group9_pathWords24, 3, [6, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group9_pathWords24.checked 18039014707727 = true from checked_of_cells (cells := group9_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w974, none, some w132, none, some w614, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, some w25,
  none, none, some w921, none, none, some w0, none, none, none, none, some w7, none,
  some w265, none, none, none, none, none, none, none, none, some w4, some w10407, none,
  some w11744, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w10446, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w11247, some w10109, some w209, some w14, some w245, some w4150, some w188,
  some w4615, some w1750, none, none, some w17, some w51, some w15, some w258, some w708, none, none, some w1749,
  none, none, none, some w158, some w111, some w1373, some w2020, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1374, some w1143, some w13121, some w165, none, none, none, none,
  none, some w87, some w21, none, some w160, some w475, none, none, none, none, none, none,
  some w96, some w23, some w882, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1796, none, none, none, none, none, none, none, none, some w11498, some w37,
  none, none, none, none, none, none, none, none, none, some w11546, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3955, none, some w4544, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w8426
]
private def group9_pathWords25 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361491887665, 0, 508224447265, 0, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 508224446995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517981943380, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 507631016005, 0, 661982181445, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 661982172295, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433956913, 14584158753, 18630613537, 23211909921, 27188110113, 31736824865, 36946990113,
  41396175905, 45504357153, 0, 0, 15729124674, 18630613554, 23211909906, 27188110098, 31764027954,
  0, 0, 45504357138, 0, 0, 0, 18630613539, 23211909651, 27188109843,
  31764027939, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373880404, 36945606228, 41373886340, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590070, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45504140135, 0,
  0, 0, 0, 0, 0, 0, 0, 41373885768, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506881673, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2017813281,
  0, 2554684193, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2554467175
]⟩

private def group9_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039014707735, group9_pathWords25, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group9_pathWords25.checked 18039014707735 = true from checked_of_cells (cells := group9_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w704, none, some w132, none, some w110, some w13, none, none,
  none, some w2, none, none, some w131, none, none, some w12, none, none, none, some w25,
  none, none, some w921, none, none, none, none, none, none, none, some w77, none,
  some w265, none, none, none, none, none, none, none, none, some w66, some w10407, none,
  some w11744, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w10446, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w11247, some w10109, some w3821, some w14, some w245, some w15098, some w526,
  some w80, some w1750, none, none, some w183, some w51, some w15, some w258, some w708, none, some w85, some w1749,
  none, none, none, some w158, some w111, some w1373, some w2020, none, none, none, none, none,
  none, none, some w264, some w168, some w1374, some w1143, some w13121, none, none, none, none, none,
  none, some w308, some w169, none, some w18935, some w19031, none, none, none, none, none, none,
  some w336, some w174, some w3678, none, none, none, none, none, none, none, none, some w385,
  some w167, some w19030, none, none, none, none, none, none, none, none, some w11498, some w161,
  none, none, none, none, none, none, none, none, none, some w11546, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3955, none, some w4544, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2434
]
private def group9_pathWords26 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361691126305, 0, 508224447265, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 508224446995,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 507631016005, 0, 661982181445, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982172295, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433956913, 14584158753, 18093742625, 23211909921, 27188110113, 32285014561, 36344969761,
  40926266145, 45504357153, 0, 0, 14049315234, 18630613554, 23211909906, 27188110098, 31764027954,
  0, 40926266130, 45504357138, 0, 0, 0, 18630613539, 23211909651, 27188109843,
  31764027939, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373880404, 36945606228, 41373886340, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 41376184389, 43506890821, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373878390, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43506881671, 0,
  0, 0, 0, 0, 0, 0, 0, 41373885768, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506881673, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2017813281,
  0, 2554684193, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586002791
]⟩

private def group9_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039014707751, group9_pathWords26, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group9_pathWords26.checked 18039014707751 = true from checked_of_cells (cells := group9_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, some w137, none, some w132, none, none, none, none, none,
  some w26, some w2, some w136, none, some w131, none, some w228, some w50, none, none, none, some w25,
  some w744, none, some w921, none, some w227, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w833, none,
  some w650, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w340, some w2440, some w245, some w2670, none,
  none, none, none, none, some w1478, some w359, some w2536, some w258, some w2669, some w913, some w124, some w88,
  none, none, none, some w1463, some w9218, some w1373, some w10168, some w881, some w123, some w93, none, none,
  none, none, some w563, some w82, none, none, none, none, none, none, none, none,
  none, some w675, some w86, some w2339, some w6153, some w1542, none, none, none, none, none, none,
  some w1420, some w90, some w1873, none, none, none, none, none, none, none, none, some w1645,
  some w113, none, none, none, none, none, none, none, none, none, some w1768, some w114,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, none, some w11049, none,
  some w1702, none, some w17413, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w7254, none, some w17414, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w14605
]
private def group9_pathWords27 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 362514326305, 0, 508224447265, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 0, 508224447250, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 362514326035, 0, 508224446995,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 0, 662265169765, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18916942625, 23161578273, 27188110113, 31751512865, 0,
  0, 0, 0, 0, 15729124370, 18916942610, 23161578258, 27188110098, 31751512850,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 18916942355, 23161578003, 27188109843,
  31751512595, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36946711653, 41373960037, 43789879141, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711638, 41391573110, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572600, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983070273, 0, 1418306337, 0, 1984469537,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1418306067,
  0, 1984469539, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023366981
]⟩

private def group9_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039014711823, group9_pathWords27, 3, [0, 2, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group9_pathWords27.checked 18039014711823 = true from checked_of_cells (cells := group9_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w137, none, some w132, none, some w110, some w13, none, none,
  none, some w2, some w136, none, some w131, none, none, some w12, none, none, none, some w25,
  some w744, none, some w921, none, none, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, some w1405, none,
  some w1910, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2071, some w2439, some w340, some w2440, some w245, some w2670, some w526,
  some w80, some w1275, none, none, some w183, some w359, some w2536, some w258, some w2669, none, some w85, some w1349,
  none, none, none, some w1463, some w9218, some w1373, some w10168, none, none, none, none, none,
  none, none, some w264, some w168, none, none, none, none, none, none, none, none,
  none, some w308, some w169, some w4161, some w4004, some w2451, none, none, none, none, none, none,
  some w1847, some w174, some w3678, none, none, none, none, none, none, none, none, some w1979,
  some w167, none, none, none, none, none, none, none, none, none, some w2171, some w161,
  none, none, none, none, none, none, none, none, none, some w2396, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2325, none, none, none, some w4122, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w11159
]
private def group9_pathWords28 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 362514326305, 0, 508224447265, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 508224447250, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 508224446995,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 0, 661982054245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157105, 14067210785, 18916942625, 23161578273, 27188110113, 31751512865, 36344969761,
  40926266145, 45507560225, 0, 0, 14049315234, 18916942610, 23161578258, 27188110098, 31751512850,
  0, 40926266130, 45507560210, 0, 0, 0, 18916942355, 23161578003, 27188109843,
  31751512595, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945605733, 41376057189, 43506763621, 0, 0, 0,
  0, 0, 0, 32373871430, 36945605718, 41373878390, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605735, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877880, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506755465, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450722081, 0, 0,
  0, 2557887265, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2585867365
]⟩

private def group9_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039014711847, group9_pathWords28, 3, [0, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group9_pathWords28.checked 18039014711847 = true from checked_of_cells (cells := group9_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, some w132, none, none, none, none, none,
  some w26, some w2, some w10384, some w845, some w131, none, some w228, some w50, none, none, none, some w25,
  some w15531, some w1527, some w921, none, some w227, some w56, none, none, none, none, some w27, none,
  none, some w311, none, none, none, none, none, none, none, some w31, none, none,
  some w650, none, none, none, none, none, none, none, some w34, none, some w5909, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w5358, none, none, none, none, none,
  none, none, none, none, none, some w5369, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, some w245, some w3061, none,
  none, none, none, none, none, some w51, some w15, some w258, some w708, some w913, some w124, some w88,
  none, none, none, some w158, some w111, some w1373, some w2020, some w881, some w123, some w93, none, none,
  none, none, some w563, some w82, none, some w2296, some w928, none, none, none, none, none,
  none, some w675, some w86, some w958, some w7956, some w1542, none, none, none, none, none, none,
  some w725, some w90, some w28667, some w9382, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w11502, some w5861,
  none, none, none, none, none, none, none, none, none, some w9370, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1385, none, none,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165
]
private def group9_pathWords29 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 508224447265, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 371267770930, 434890119730, 508224447250, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 371267770915, 434890119715, 508224446995,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265365590, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265357640, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700641072265,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 27188110113, 31764027937, 0,
  0, 0, 0, 0, 0, 18630613554, 23211909906, 27188110098, 31764027954,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27188109843,
  31764027939, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 36945622612, 41391584852, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36946712421, 41391585349, 43789879141, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 41374155862, 43790074966, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41374147912, 43790067016,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43511075977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1737073171, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270
]⟩

private def group9_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039014736399, group9_pathWords29, 3, [2, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group9_pathWords29.checked 18039014736399 = true from checked_of_cells (cells := group9_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w3182, some w132, some w2697, some w110, some w13, none, none,
  some w6534, some w2, some w30394, some w1982, some w131, some w1880, some w11733, some w12, none, none, none, some w25,
  some w30392, none, some w921, some w2512, some w11732, some w9506, none, none, none, none, some w77, none,
  none, some w311, none, none, none, none, none, none, none, some w66, none, none,
  some w31854, some w32947, none, none, none, none, none, none, some w74, none, some w3567, some w2406,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w5358, none, none, none, none, none,
  none, none, none, none, none, some w5369, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w15, some w258, none, none, none, some w9406,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w308, none, none, none, some w3691, none, none, none, none, none, none,
  none, none, none, some w3176, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4307, some w312,
  none, none, none, some w6868, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w17369, none, none, none, some w14851, none, none,
  none, none, none, none, none, none, none, some w24963
]
private def group9_pathWords30 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434918561905, 508224447265, 591131858545, 654820260385,
  728121033505, 0, 0, 251662788370, 298089816850, 371266455970, 434926880530, 508224447250, 591149754130,
  653999412130, 728121033490, 0, 0, 0, 298089816595, 371265804355, 0, 508224446995,
  591129961795, 653999411875, 728069730595, 0, 0, 0, 0, 371390554420, 0,
  0, 591147398740, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 653969725285, 728067348325, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654733620310, 728115590230, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265357640, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700641072265,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 23211909906, 27188110098, 0,
  0, 0, 45504358162, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793171269, 0, 0, 0, 45507224389, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507228758, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450722066, 1737073426,
  0, 0, 0, 2739234578, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1729274693, 0, 0, 0, 2844201797, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2719450198
]⟩

private def group9_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039014736423, group9_pathWords30, 2, [1, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group9_pathWords30.checked 18039014736423 = true from checked_of_cells (cells := group9_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w19342, some w19352, some w3, some w30400, none, some w132, some w2402, some w19747, some w1516, none, none,
  some w26, some w2, some w6190, some w3867, some w131, some w473, some w228, some w1515, none, none, none, some w25,
  none, some w2996, some w921, some w2560, some w227, some w56, none, none, none, none, some w27, none,
  none, some w426, none, none, none, none, none, none, none, some w31, none, none,
  some w31851, some w13489, none, none, none, none, none, none, some w34, none, some w2461, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w15677, none, none, none, none, none,
  none, none, none, none, none, some w15706, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w15, some w258, none, none, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w675, none, none, none, some w739, none, none, none, none, none, none,
  none, none, none, some w1434, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2065, some w6842,
  none, none, none, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w14548, none, none, none, some w4761, none, none,
  none, none, none, none, none, none, none, some w17747
]
private def group9_pathWords31 : PathTable 10 := ⟨#[
  0, 182943311665, 237922458145, 298089816865, 371299358785, 0, 508224447265, 591132058945, 653999421985,
  728069731105, 0, 0, 251665994770, 298089816850, 371307676690, 434885855650, 508224447250, 591152960530,
  654820250530, 728069731090, 0, 0, 0, 298089816595, 0, 434885007475, 508224446995,
  591129761395, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591129704020, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 653928314725, 728065259365, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654775030870, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982242120, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696111223945,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 23211909906, 27188110098, 0,
  0, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793170757, 0, 0, 0, 45507354949, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1418306322, 1699246866,
  0, 0, 0, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1731862853, 0, 0, 0, 2844209477, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2721547350
]⟩

private def group9_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039014834703, group9_pathWords31, 2, [1, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group9_pathWords31.checked 18039014834703 = true from checked_of_cells (cells := group9_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w19342, some w1, some w3, some w2306, some w1981, some w132, some w107, some w19747, some w1516, none, none,
  none, some w2, none, none, some w131, none, none, some w1515, none, none, none, some w25,
  none, none, some w921, none, none, some w0, none, none, none, none, some w7, none,
  none, some w426, none, none, none, none, none, none, none, some w4, none, none,
  some w196, some w1937, none, none, none, none, none, none, some w5, none, some w19779, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w15677, none, none, none, none, none,
  none, none, none, none, none, some w15706, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14, some w245, none, none,
  some w2023, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w87, none, none, some w18923, some w189, none, none, none, none, none, none,
  none, none, some w181, some w523, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w19056, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1702, some w4966, none, none, some w193, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w7783, none, none, some w2068, some w1539, none, none,
  none, none, none, none, none, none, some w612, some w17747, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4128
]
private def group9_pathWords32 : PathTable 10 := ⟨#[
  0, 182943311665, 251665994785, 298089816865, 371307676705, 434910103345, 508224447265, 591152960545, 653999421985,
  728069731105, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 728069731090, 0, 0, 0, 298089816595, 0, 0, 508224446995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591129704020, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 728066242405, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 661982250070, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982242120, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696111223945,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 23211909921, 27188110113, 0, 0,
  40874963745, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 0, 0, 41373890629, 45507351109, 0, 0, 0,
  0, 0, 0, 0, 0, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43544630409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1418306337, 1699246881, 0,
  0, 2557891617, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073221, 0, 0, 2557678149, 2844209733, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830, 2721547350, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2742441097
]⟩

private def group9_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039014834711, group9_pathWords32, 2, [0, 4, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group9_pathWords32.checked 18039014834711 = true from checked_of_cells (cells := group9_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w24, some w19352, some w3, some w30401, some w994, some w132, none, some w110, some w13, none, none,
  none, some w2, none, none, some w131, none, none, some w12, none, none, none, some w25,
  none, none, some w921, none, none, none, none, none, none, none, some w77, none,
  none, some w426, none, none, none, none, none, none, none, some w66, none, none,
  some w1910, none, none, none, none, none, none, none, some w74, none, some w19779, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w15677, none, none, none, none, none,
  none, none, none, none, none, some w15706, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w14, some w245, some w3061, some w526,
  some w80, some w449, none, none, some w25994, some w51, some w15, some w258, some w708, none, some w85, some w204,
  none, none, none, some w158, some w111, some w1373, some w2020, none, none, none, none, none,
  none, none, some w264, some w168, none, some w1522, some w1226, none, none, none, none, none,
  none, some w308, some w169, some w1218, some w18923, some w2451, none, none, none, none, none, none,
  some w336, some w174, some w28681, some w29003, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w28680, some w29002,
  none, none, none, none, none, none, none, none, none, some w19056, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2325, some w4966, none, none, some w2163, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1614, none, none, some w24772, none, none, none,
  none, none, none, none, none, none, some w1670
]
private def group9_pathWords33 : PathTable 10 := ⟨#[
  0, 182946518065, 237922458145, 298089816865, 371301325345, 434923674145, 508224447265, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 508224446995,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591129704020, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 661982054245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982250070, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982242120, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696111223945,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211909921, 27188110113, 31764027937, 36344969761,
  40926266145, 45507564593, 0, 0, 14870153634, 18630613554, 23211909906, 27188110098, 31764027954,
  0, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27188109843,
  31764027939, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36945753684, 41373890132, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945606501, 41373890629, 43506763621, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41376253014, 43506959446, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376245064, 43506951496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43544630409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450722081, 1699246881, 0,
  0, 2557891633, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073477, 0, 0, 2586015813, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2585867350
]⟩

private def group9_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039014834727, group9_pathWords33, 3, [0, 4, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group9_pathWords33.checked 18039014834727 = true from checked_of_cells (cells := group9_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, some w1301, some w84, some w132, none, none, none, none, none,
  some w26, some w2, some w1300, some w83, some w131, none, some w228, some w50, none, none, none, some w25,
  some w6538, some w322, some w921, none, some w227, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w694,
  some w650, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w202, some w245, some w3061, none,
  none, none, none, none, none, some w51, some w203, some w258, some w708, some w913, some w124, some w88,
  none, none, none, some w158, some w1120, some w1373, some w2020, some w881, some w123, some w93, none, none,
  none, none, some w563, some w82, none, none, none, none, none, none, none, none,
  none, some w675, some w86, some w7373, some w1948, some w1542, none, none, none, none, none, none,
  some w725, some w90, some w1873, none, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w7254, none, none, none,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w17686
]
private def group9_pathWords34 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 371322364705, 434991899425, 508224447265, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 371322364690, 434991899410, 508224447250, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 371322364435, 434991899155, 508224446995,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 662265169765, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 22675039009, 27188110113, 31764027937, 0,
  0, 0, 0, 0, 0, 18630613554, 22675038994, 27188110098, 31764027954,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 18630613539, 22675038739, 27188109843,
  31764027939, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36945610597, 41391572837, 43789879141, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 41391573110, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1418306067,
  0, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2585872229
]⟩

private def group9_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039014965775, group9_pathWords34, 3, [2, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group9_pathWords34.checked 18039014965775 = true from checked_of_cells (cells := group9_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w1301, some w84, some w132, none, some w110, some w13, none, none,
  none, some w2, some w1300, some w83, some w131, none, none, some w12, none, none, none, some w25,
  some w6538, some w322, some w921, none, none, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, none, some w967,
  some w1910, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w202, some w245, some w3061, some w526,
  some w80, some w449, none, none, some w183, some w51, some w203, some w258, some w708, none, some w85, some w204,
  none, none, none, some w158, some w1120, some w1373, some w2020, none, none, none, none, none,
  none, none, some w264, some w168, none, none, none, none, none, none, none, none,
  none, some w308, some w169, some w3282, some w2299, some w2451, none, none, none, none, none, none,
  some w336, some w174, some w3678, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2325, none, none, none, some w6409, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w17690
]
private def group9_pathWords35 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371322364705, 434991899425, 508224447265, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 371322364690, 434991899410, 508224447250, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 371322364435, 434991899155, 508224446995,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 591129692005, 661982054245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 22675039009, 27188110113, 31764027937, 36344969761,
  40926266145, 45507564593, 0, 0, 14049315234, 18630613554, 22675038994, 27188110098, 31764027954,
  0, 40926266130, 45507564594, 0, 0, 0, 18630613539, 22675038739, 27188109843,
  31764027939, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945741669, 41373878117, 43506763621, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373878390, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450722081, 0, 0,
  0, 2557753889, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2586003301
]⟩

private def group9_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039014965799, group9_pathWords35, 3, [0, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group9_pathWords35.checked 18039014965799 = true from checked_of_cells (cells := group9_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, some w1591, some w132, none, none, none, none, none,
  some w26, some w2, none, some w1590, some w131, none, some w228, some w50, none, none, none, some w25,
  none, some w9430, some w921, none, some w227, some w56, none, none, none, none, some w27, some w782,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  some w650, none, none, none, none, none, none, none, some w34, some w906, some w7493, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w274, some w14, some w245, some w2750, none,
  none, none, none, none, some w1477, some w273, some w15, some w258, some w3158, some w913, some w124, some w88,
  none, none, none, some w1052, some w111, some w1373, some w9249, some w881, some w123, some w93, none, none,
  none, none, some w1582, some w82, none, none, none, none, none, none, none, none,
  none, some w675, some w86, none, some w6153, some w1542, none, none, none, none, none, none,
  some w725, some w90, some w18926, some w19088, none, none, none, none, none, none, none, some w1552,
  some w113, none, none, none, none, none, none, none, none, none, some w1745, some w114,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1385, none, none,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165
]
private def group9_pathWords36 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 443799937825, 508224447265, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 443799937810, 508224447250, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 443799937555, 508224446995,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 662265169750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18648507169, 23211909921, 27188110113, 31483077409, 0,
  0, 0, 0, 0, 15729120274, 18648507154, 23211909906, 27188110098, 31483077394,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 18648506899, 23211909651, 27188109843,
  31483077139, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23498207764,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 0, 41373960037, 43789879141, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 41373960022, 43789879126, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1737073171, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270
]⟩

private def group9_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039015227919, group9_pathWords36, 3, [2, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group9_pathWords36.checked 18039015227919 = true from checked_of_cells (cells := group9_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w1591, some w132, none, some w110, some w13, none, none,
  none, some w2, none, some w1590, some w131, none, none, some w12, none, none, none, some w25,
  none, some w9430, some w921, none, none, none, none, none, none, none, some w77, some w1162,
  none, none, none, none, none, none, none, none, none, some w66, none, none,
  some w1910, none, none, none, none, none, none, none, some w74, some w1245, some w15676, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w1899, some w274, some w14, some w245, some w2750, some w526,
  some w80, some w973, none, none, some w183, some w273, some w15, some w258, some w3158, none, some w85, some w993,
  none, none, none, some w1052, some w111, some w1373, some w9249, none, none, none, none, none,
  none, none, some w1599, some w168, none, none, none, none, none, none, none, none,
  none, some w308, some w169, none, some w4004, some w2451, none, none, none, none, none, none,
  some w336, some w174, some w18933, some w15363, none, none, none, none, none, none, none, some w1521,
  some w167, none, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1822, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w8391, none, none, some w2738, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1670
]
private def group9_pathWords37 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 443799937825, 508224447265, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 443799937810, 508224447250, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 443799937555, 508224446995,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 661982054245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 661982054230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 14050433569, 18648507169, 23211909921, 27188110113, 31483077409, 36344969761,
  40926266145, 45507494689, 0, 0, 14049315234, 18648507154, 23211909906, 27188110098, 31483077394,
  0, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27188109843,
  31483077139, 0, 0, 0, 0, 0, 0, 0, 23498203444,
  27793170740, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 41376057189, 43506763621, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41376057174, 43506763606, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1702380321, 0,
  0, 2557821729, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2585867350
]⟩

private def group9_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039015227943, group9_pathWords37, 3, [0, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group9_pathWords37.checked 18039015227943 = true from checked_of_cells (cells := group9_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, some w132, none, none, none, none, none,
  some w26, some w2, none, none, some w131, none, some w228, some w50, none, none, none, some w25,
  none, none, some w921, none, some w227, some w56, none, none, none, none, some w27, none,
  none, none, some w598, none, none, none, none, none, none, some w31, none, none,
  some w650, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w5359, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, some w245, some w3061, none,
  none, none, none, none, none, some w51, some w15, some w258, some w708, some w913, some w124, some w88,
  none, none, none, some w158, some w111, some w1373, some w2020, some w881, some w123, some w93, none, none,
  none, none, some w563, some w82, none, none, some w2449, some w1009, none, none, none, none,
  none, some w675, some w86, none, some w1057, some w1542, none, none, none, none, none, none,
  some w725, some w90, some w5283, none, none, none, none, none, none, none, none, some w781,
  some w113, some w8604, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w24029, none,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4548
]
private def group9_pathWords38 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 508224447265, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 508224447250, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 0, 508224446995,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265415015, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 27188110113, 31764027937, 0,
  0, 0, 0, 0, 0, 18630613554, 23211909906, 27188110098, 31764027954,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27188109843,
  31764027939, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 0, 41374217812, 43790136916, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 0, 41391589221, 43789879141, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 41391588438, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43790124391, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1985249571, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2585871719
]⟩

private def group9_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039016800783, group9_pathWords38, 3, [2, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group9_pathWords38.checked 18039016800783 = true from checked_of_cells (cells := group9_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w3865, none, some w30939, none, some w110, some w13, none, none,
  some w26, some w2, some w824, none, some w9436, none, some w228, some w12, none, none, none, some w25,
  some w3557, none, some w30938, none, some w227, some w56, none, none, none, none, some w27, none,
  some w699, none, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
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
  none, none, none, none, none, none, none, none, none, some w6833, some w14459, none,
  none, none, none, none, some w5219, some w1538, none, none, some w3644, none, none, none,
  none, none, some w398, some w3519, none, none, none, none, none, none, none, none,
  some w611, some w5511, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1992
]
private def group9_pathWords39 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390554945, 0, 508292637505, 0, 654820260385,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 0, 508292641810, 0,
  654820250530, 728121033490, 0, 0, 0, 298089816595, 371390554435, 0, 508292636995,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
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
  0, 0, 0, 714626097, 878221857, 0, 0, 0, 0,
  0, 2555656737, 2844082977, 0, 0, 983061522, 0, 0, 0,
  0, 0, 2557891602, 2844082962, 0, 0, 0, 0, 0,
  0, 0, 0, 2557891603, 2844082467, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866697
]⟩

private def group9_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039031480879, group9_pathWords39, 2, [0, 1, 2, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group9_pathWords39.checked 18039031480879 = true from checked_of_cells (cells := group9_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, none, none, none, some w228, some w50, none, none, none, some w25,
  none, none, none, none, some w227, some w56, none, none, none, none, some w27, some w344,
  some w699, none, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, some w275, none,
  none, none, none, none, some w436, some w51, some w15, some w8494, some w289, some w913, some w124, some w88,
  none, none, none, some w158, some w111, some w7871, some w1158, some w881, some w123, some w93, none, none,
  none, none, some w563, some w986, some w3662, none, none, none, none, none, none, none,
  none, some w400, some w86, none, none, none, none, none, none, none, none, none,
  some w479, some w90, some w4371, some w2081, none, none, none, none, none, none, none, some w662,
  some w113, none, none, none, none, none, none, none, none, none, some w711, some w114,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3644, none, none, none,
  none, none, some w398, some w1641, none, none, none, none, none, none, none, none,
  some w611, some w2166, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1992
]
private def group9_pathWords40 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 0, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  508292641300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 31768290081, 0,
  0, 0, 0, 0, 15729124626, 18630613554, 23211909906, 27788579746, 31768290066,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27788579491,
  31768289811, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27256304148, 31768289812, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 41391577206, 43789867126, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983061522, 0, 0, 0,
  0, 0, 2557891602, 2844222738, 0, 0, 0, 0, 0,
  0, 0, 0, 2557891603, 2844222739, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866697
]⟩

private def group9_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039031480911, group9_pathWords40, 3, [1, 2, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group9_pathWords40.checked 18039031480911 = true from checked_of_cells (cells := group9_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w2906, none, none, some w110, some w13, none, none,
  none, some w2, none, some w1491, none, none, none, some w12, none, none, none, some w25,
  none, some w2005, none, none, none, none, none, none, none, none, some w77, some w344,
  some w633, none, some w2917, some w1781, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w812, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w4764, some w209, some w14, some w3830, some w275, some w526,
  some w80, some w449, none, none, some w436, some w51, some w15, none, some w289, none, some w85, some w1132,
  none, none, none, some w158, some w111, none, some w1158, none, some w7945, some w1251, none, none,
  none, none, some w264, some w1571, some w2256, some w9288, some w3545, some w3550, none, none, none, none,
  none, some w400, some w169, none, none, none, none, none, none, none, none, none,
  some w479, some w174, some w4371, some w1793, none, none, none, none, none, none, none, some w662,
  some w167, none, none, none, none, none, none, none, none, none, some w711, some w161,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, none, none, none, some w5219, some w1538, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w5220, some w25710,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4124
]
private def group9_pathWords41 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690740305, 0, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 444690810130, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 444690732355, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690800980,
  508292636980, 0, 654820059700, 728121020980, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 13599536721, 18630613537, 23211909921, 27788589601, 31768290081, 36344969761,
  40926266145, 45507564593, 0, 0, 15729124626, 18630613554, 23211909906, 0, 31768290066,
  0, 40926266130, 45507563826, 0, 0, 0, 18630613539, 23211909651, 0,
  31768289811, 0, 40926253731, 45507563811, 0, 0, 0, 0, 23211909684,
  27256299828, 31768289844, 36344769076, 40926253620, 45507563828, 0, 0, 0, 0,
  0, 27793175061, 32373871429, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36945605718, 41391577206, 43506751606, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 0, 0,
  0, 2555656737, 2844082977, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557890868, 2844070452, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719171977
]⟩

private def group9_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039031480935, group9_pathWords41, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group9_pathWords41.checked 18039031480935 = true from checked_of_cells (cells := group9_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, none, some w614, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w490,
  some w112, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w209, some w14, some w9233, some w275, some w1375,
  some w2504, some w141, none, none, some w17, some w51, some w15, some w373, some w289, none, none, some w142,
  none, none, none, some w158, some w111, some w2597, some w1158, none, some w16, some w92, none, none,
  none, none, some w73, some w406, some w956, none, some w162, some w365, none, none, none, none,
  none, some w752, some w21, none, none, none, none, none, none, none, none, none,
  some w862, some w23, some w7399, some w1069, none, none, none, none, none, none, none, some w1053,
  some w35, none, none, none, none, none, none, none, none, none, some w1129, some w37,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4746, some w1008,
  none, none, none, none, none, some w3267, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4748, none, none, none, none,
  none, some w5792, none, none, none, none, none, none, none, none, none, some w3382
]
private def group9_pathWords42 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 0, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690731860,
  508292641060, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630613537, 23211909921, 27788585521, 31768290081, 36344965681,
  40926263841, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 31768290066,
  0, 0, 45507564306, 0, 0, 0, 18630613539, 23211909651, 27793171539,
  31768289811, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 0, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793170741, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36946650198, 41373882486, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983061537, 1166648097, 0, 0, 0,
  0, 0, 2844082737, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1166647827, 0,
  0, 0, 0, 0, 2844082707, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844078372
]⟩

private def group9_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039031481111, group9_pathWords42, 3, [0, 2, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group9_pathWords42.checked 18039031481111 = true from checked_of_cells (cells := group9_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, some w730, none, some w9435, none, some w228, some w50, none, none, none, some w25,
  some w1589, none, some w13337, none, some w227, some w56, none, none, none, none, some w27, none,
  some w699, none, some w8073, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, some w275, none,
  none, none, none, none, none, some w10113, some w15, some w8482, some w289, some w913, some w124, some w88,
  none, none, none, some w14897, some w111, some w11308, some w1158, some w881, some w123, some w93, none, none,
  none, none, some w563, some w986, some w3662, some w1109, some w11500, some w13177, none, none, none, none,
  none, some w675, some w86, none, some w11517, none, none, none, none, none, none, none,
  some w725, some w90, some w4811, some w2081, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4748, none, none, none, none,
  some w611, none, none, none, none, none, none, none, none, none, some w6072
]
private def group9_pathWords43 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 0, 507147491890, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361154255395, 0, 507147491875,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 662265296980, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 31768290081, 0,
  0, 0, 0, 0, 0, 17554774578, 23211909906, 26111154738, 31768290066,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 17554774563, 23211909651, 26111154723,
  31768289811, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27256304148, 31768289812, 36946712148, 41374087252, 43790006356, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 0, 41391581061, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 41373948022, 43789867126, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1166647827, 0,
  0, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2586973780
]⟩

private def group9_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039031481871, group9_pathWords43, 3, [2, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group9_pathWords43.checked 18039031481871 = true from checked_of_cells (cells := group9_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w4394, none, some w4199, none, some w110, some w13, none, none,
  none, some w2, some w4396, none, some w3562, none, some w32140, some w12, none, none, none, some w25,
  none, none, some w3872, none, some w32016, none, none, none, none, none, some w77, none,
  some w633, none, some w8073, none, none, none, none, none, none, some w66, none, none,
  some w4652, some w3332, none, none, none, none, none, none, some w74, none, some w812, none,
  none, none, none, none, none, none, none, some w81, some w31865, some w32959, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w25881, none, none, none, none, some w275, none,
  some w80, some w449, none, none, none, none, none, none, some w289, none, some w85, some w29296,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w28508, some w29985, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, some w6833, none, none,
  none, none, some w3130, none, some w5219, some w1538, none, none, none, none, none, none,
  some w9120, none, some w14714, some w3519, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w24687, some w2588, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4124
]
private def group9_pathWords44 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361627223905, 0, 517982078305, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 361760323090, 0, 517983196690, 0,
  662303176210, 728121033490, 0, 0, 0, 298089816595, 0, 0, 517981955395,
  0, 661985396035, 0, 0, 0, 0, 0, 371390554420, 0,
  508292636980, 0, 662265296980, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 654815961925, 728120763205, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 654248124775, 728085242215, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11329177441, 0, 0, 0, 0, 31768290081, 0,
  40926266145, 45507564593, 0, 0, 0, 0, 0, 0, 31768290066,
  0, 40926266130, 43827885586, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40890474855, 45505327463, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714626097, 0, 0, 0, 0, 1985231393,
  0, 2555656737, 2844082977, 0, 0, 0, 0, 0, 0,
  1985518130, 0, 2587121170, 2844082962, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2555654503, 2719171943,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719171977
]⟩

private def group9_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039031481895, group9_pathWords44, 2, [0, 1, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group9_pathWords44.checked 18039031481895 = true from checked_of_cells (cells := group9_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, some w2691, none, some w32028, none, none, none,
  some w26, some w2, some w4016, none, some w422, none, some w6574, some w50, none, none, none, some w25,
  some w3077, none, some w2614, none, some w32010, some w56, none, none, none, none, some w27, none,
  some w699, none, some w2365, none, none, none, none, none, none, some w31, none, none,
  some w2700, some w374, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, some w31863, some w11781, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w10119, none, none, some w275, none,
  some w15340, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w158, none, none, some w1158, none, some w123, none, none, none,
  none, none, none, none, some w27320, none, some w28516, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w13096, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23417, some w2735,
  none, none, some w24110, none, some w24689, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4748, none, none, some w17430, none,
  some w611, none, none, none, none, none, none, none, some w17451, none, some w14691, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w17650
]
private def group9_pathWords45 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 517982086465, 0, 662018950465,
  0, 0, 0, 251665994770, 298089816850, 361102805410, 0, 517983327250, 0,
  662338819090, 728121033010, 0, 0, 0, 298089816595, 361090352995, 0, 517981947235,
  0, 661983168355, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 661982181460, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 654818550085, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 654245536615, 728085111655, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18664012321, 0, 0, 31768290081, 0,
  41396176193, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 18630613539, 0, 0,
  31768289811, 0, 40926265635, 0, 0, 0, 0, 0, 0,
  0, 32302670356, 0, 40892604948, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40890344295, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 911776289, 1166500641, 0, 0, 2018916897,
  0, 2555787809, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1166647827, 0,
  0, 1985518115, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 2018914836, 0, 2555785748, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2555646823
]⟩

private def group9_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039031484943, group9_pathWords45, 2, [0, 2, 3, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group9_pathWords45.checked 18039031484943 = true from checked_of_cells (cells := group9_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w8004, none, some w30888, none, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  some w744, none, some w30887, none, none, none, none, none, none, none, some w77, none,
  some w633, none, none, none, none, none, none, none, none, some w66, some w1405, none,
  some w31999, none, none, none, none, none, none, none, some w74, none, some w812, none,
  none, none, none, none, none, none, none, some w81, some w31998, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, some w25949, some w209, some w7312, none, some w27180, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w26231, some w111, none, some w1158, none, none, none, none, none,
  none, none, some w264, none, some w2256, none, none, none, none, none, none, none,
  none, none, some w169, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14459, some w23575,
  some w23777, none, some w24113, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4748, some w2736, none, some w17430, none,
  none, none, none, none, none, none, some w14531, none, some w1788, none, none, none,
  none, none, none, none, none, none, some w4542
]
private def group9_pathWords46 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 362514326065, 0, 507972788785, 0, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 507972788755,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  508292636980, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 0, 661982046085, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982045575, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 14065113633, 18630613537, 22657145377, 0, 31748299297, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 18883387923, 23211909651, 0,
  31768289811, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  0, 31768289844, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373871429, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 878221857, 1180211745, 1484145441, 0, 2018919201,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1166647827, 1450744355,
  0, 1985518115, 0, 0, 0, 0, 0, 0, 0,
  1486496052, 0, 2023366964, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023367493
]⟩

private def group9_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17764153582119, group9_pathWords46, 2, [0, 2, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group9_pathWords46.checked 17764153582119 = true from checked_of_cells (cells := group9_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w13328, none, none, some w228, some w50, none, none, none, some w25,
  none, some w19482, none, none, some w227, some w56, none, none, none, none, some w27, some w13326,
  some w699, some w311, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, some w275, none,
  none, none, none, none, some w10111, some w51, some w15, some w8494, some w289, some w913, some w124, some w88,
  none, none, none, some w158, some w111, some w7871, some w1158, some w881, some w123, some w93, none, none,
  none, none, some w563, some w986, some w3662, some w2296, some w928, none, none, none, none, none,
  none, some w675, some w86, some w958, none, none, none, none, none, none, none, none,
  some w725, some w90, some w13128, some w2081, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w10291, some w114,
  none, none, none, none, none, none, none, none, none, some w9381, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3644, some w2064, none, none,
  none, none, none, none, none, none, none, some w4748
]
private def group9_pathWords47 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 442722982450, 0, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 442722982435, 0,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 442703190100,
  508292641300, 591147398740, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 31768290081, 0,
  0, 0, 0, 0, 15728994066, 18630613554, 23211909906, 27788579746, 31768290066,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27788579491,
  31768289811, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27256304148, 31768289812, 36945622612, 41391584852, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36946712421, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 41391585366, 43789867126, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391584856, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43790067081, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983061522, 1166648082, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1166647827
]⟩

private def group9_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039031513615, group9_pathWords47, 3, [1, 2, 3]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group9_pathWords47.checked 18039031513615 = true from checked_of_cells (cells := group9_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w3182, none, some w2697, some w110, some w13, none, none,
  none, some w2, none, some w1982, none, some w1880, none, some w12, none, none, none, some w25,
  none, some w30640, none, some w2512, none, none, none, none, none, none, some w77, some w13326,
  some w633, some w311, some w31869, some w32962, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w3567, some w2406,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, none, some w3830, none, none,
  some w80, some w449, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1571, none, none, some w28518, some w29999, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3164, some w3176, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w9381, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, some w1895, none, none, some w5219, some w1538, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w23843, none, none, some w24690, some w9189,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1670, some w12658, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4124
]
private def group9_pathWords48 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434918561905, 0, 591131858545, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 434926880530, 0, 591149754130,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 442694731075, 0,
  591129961795, 0, 0, 0, 0, 0, 0, 371390554420, 442703190100,
  508292636980, 591147398740, 654285285940, 728087597620, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654733620310, 728115590230, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 0, 27788589601, 0, 0,
  40926266145, 45507564593, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27256299828, 0, 0, 40892830260, 45505474868, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 40920822870, 45507228758, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43790067081, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 1736786721, 0,
  0, 2555656737, 2844082977, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703350836, 0, 0, 2555801908, 2844201524, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2585867350, 2736879702, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719171977
]⟩

private def group9_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039031513639, group9_pathWords48, 2, [0, 3, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group9_pathWords48.checked 18039031513639 = true from checked_of_cells (cells := group9_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, some w30656, none, some w2402, none, none, none, none,
  some w26, some w2, none, some w6982, none, some w473, some w228, some w50, none, none, none, some w25,
  none, some w2996, none, some w2560, some w227, some w56, none, none, none, none, some w27, some w6545,
  some w699, some w426, some w31874, some w7023, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w2461, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w158, none, some w7871, none, none, some w123, some w93, none, none,
  none, none, none, some w986, none, none, some w8572, some w13256, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w761, some w1434, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6952, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4748, none, some w8395, none, none,
  some w611, some w5511, none, none, none, none, none, some w11085, none, none, some w12616, some w3138,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165, some w17736, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1992
]
private def group9_pathWords49 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 443231601985, 0, 591132058945, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 443364693010, 0, 591152960530,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 434885007475, 0,
  591129761395, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 443206506580,
  508292641300, 591129704020, 654285447700, 728087605780, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654775030870, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 18630613539, 0, 27788579491,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 0,
  27256304148, 0, 0, 40892838420, 45505475348, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506951561, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1166647827, 0,
  1703518739, 0, 0, 2557891603, 2844082467, 0, 0, 0, 0,
  0, 1703358996, 0, 0, 2557714964, 2844209684, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270, 2719184982, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866697
]⟩

private def group9_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039031611919, group9_pathWords49, 2, [2, 3, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group9_pathWords49.checked 18039031611919 = true from checked_of_cells (cells := group9_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2002, none, some w107, some w614, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w6545,
  some w112, some w426, none, some w1220, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w6883, some w7843, some w209, some w14, some w9233, some w275, some w1375,
  some w418, some w2153, none, none, some w17, some w51, some w15, some w5533, some w289, some w246, none, some w2173,
  none, none, none, some w158, some w111, some w2537, some w1158, some w2149, some w16, some w92, none, none,
  none, none, some w73, some w406, some w956, some w1522, some w2679, some w3690, none, none, none, none,
  none, some w87, some w21, some w1218, none, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, some w2606, none, none, none, none, none, none, none, none, some w6943, some w37,
  none, none, none, none, none, none, none, none, none, some w6952, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1411, none, none, some w5497, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612, some w17736, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group9_pathWords50 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 443364693025, 0, 591152960545, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 443206506580,
  508292641060, 591129704020, 0, 728087605540, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434026801, 14870420001, 18630613537, 23211909921, 27788585521, 31768290081, 36344965681,
  41397146657, 45505475361, 0, 0, 15729124674, 18630613554, 23211909906, 27710293314, 31768290066,
  36947060034, 0, 45505475346, 0, 0, 0, 18630613539, 23211909651, 27181881459,
  31768289811, 36945811059, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 36945753684, 40892838180, 45505475364, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36945606501, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45505323319, 0,
  0, 0, 0, 0, 0, 0, 0, 41373890136, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506951561, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1703519009, 0,
  0, 2555802401, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830, 2719184982, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group9_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039031611927, group9_pathWords50, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group9_pathWords50.checked 18039031611927 = true from checked_of_cells (cells := group9_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w383, none, some w387, none, none, none, none, none, none,
  some w26, some w382, none, some w386, none, none, some w228, some w50, none, none, none, some w1219,
  none, some w1350, none, none, some w227, some w56, none, none, none, none, some w27, none,
  some w699, none, none, none, none, none, none, none, none, some w31, none, some w694,
  none, none, none, none, none, none, none, none, some w34, none, some w5356, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w5355, none, none, none, none, none,
  none, none, none, none, none, some w5631, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w9211, some w202, some w10149, some w2254, none,
  none, none, none, none, none, some w3969, some w203, some w4996, some w2253, some w913, some w124, some w88,
  none, none, none, some w9212, some w1120, some w12863, some w6912, some w881, some w123, some w93, none, none,
  none, none, some w563, some w986, some w3662, none, none, none, none, none, none, none,
  none, some w675, some w86, some w7373, some w1948, none, none, none, none, none, none, none,
  some w725, some w90, some w15315, some w11570, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w18925, some w7974,
  none, none, none, none, none, none, none, none, none, some w19040, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w8395, none, none,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165
]
private def group9_pathWords51 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 306646197025, 0, 443548279585, 0, 0, 0,
  0, 0, 0, 251665994770, 306646197010, 0, 443548279570, 0, 0,
  654820250530, 728121033010, 0, 0, 0, 306646196755, 0, 443548279315, 0,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265165910, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265165400, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637996425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 19165387297, 22675039009, 27721767457, 31231419169, 0,
  0, 0, 0, 0, 0, 19165387314, 22675038994, 27721767474, 31231419154,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 19165387299, 22675038739, 27721767459,
  31231418899, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27256304148, 31768289812, 0, 0, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36945610597, 41391572837, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 41373956182, 43789875286, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373955672, 43789874776,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43508000137, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1703518739, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270
]⟩

private def group9_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039031742991, group9_pathWords51, 3, [2, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group9_pathWords51.checked 18039031742991 = true from checked_of_cells (cells := group9_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, none, none, none, some w228, some w50, none, none, none, some w25,
  none, none, none, none, some w227, some w56, none, none, none, none, some w27, some w7448,
  some w699, none, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, some w813, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w274, some w14, some w1971, some w275, none,
  none, none, none, none, some w1477, some w273, some w15, some w2168, some w289, some w913, some w124, some w88,
  none, none, none, some w1052, some w111, some w7327, some w1158, some w881, some w123, some w93, none, none,
  none, none, some w1582, some w986, some w12898, none, none, none, none, none, none, none,
  none, some w675, some w86, none, none, none, none, none, none, none, none, none,
  some w725, some w90, some w3166, some w2081, none, none, none, none, none, none, none, some w1552,
  some w113, none, none, none, none, none, none, none, none, none, some w1745, some w114,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, some w14457, some w11048, some w1008,
  none, none, none, none, none, none, none, none, some w3644, some w2064, none, none,
  none, none, none, none, none, none, none, some w4748
]
private def group9_pathWords52 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 0, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 443868131860,
  508292641300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18648507169, 23211909921, 27741758241, 31768290081, 0,
  0, 0, 0, 0, 15729120274, 18648507154, 23211909906, 27741758226, 31768290066,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 18648506899, 23211909651, 27741757971,
  31768289811, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23498207764,
  27256304148, 31551271444, 0, 0, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 41391572342, 43789867126, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714634561, 983070017, 1166648097, 0, 0, 0,
  0, 0, 0, 0, 0, 983061522, 1166648082, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1166647827
]⟩

private def group9_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039032005135, group9_pathWords52, 3, [0, 1, 2, 3]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group9_pathWords52.checked 18039032005135 = true from checked_of_cells (cells := group9_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, none, some w1111, none, some w228, some w50, none, none, none, some w25,
  none, none, some w1556, none, some w227, some w56, none, none, none, none, some w27, none,
  some w699, none, some w598, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, some w275, none,
  none, none, none, none, none, some w51, some w15, some w1618, some w289, some w913, some w124, some w88,
  none, none, none, some w158, some w111, some w2287, some w1158, some w881, some w123, some w93, none, none,
  none, none, some w563, some w986, some w3662, none, some w2449, some w1009, none, none, none, none,
  none, some w675, some w86, none, some w1057, none, none, none, none, none, none, none,
  some w725, some w90, some w4811, some w2081, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4748, none, none, none, none,
  some w611, none, none, none, none, none, none, none, none, none, some w17706
]
private def group9_pathWords53 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 508217039410, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 0, 508217039395,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 31768290081, 0,
  0, 0, 0, 0, 0, 18630613554, 23211909906, 27180702258, 31768290066,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27180702243,
  31768289811, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27256304148, 31768289812, 0, 41374217812, 43790136916, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 0, 41391589221, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 41373948022, 43789867126, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1166647827, 0,
  0, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2586974292
]⟩

private def group9_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039033577999, group9_pathWords53, 3, [2, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group9_pathWords53.checked 18039033577999 = true from checked_of_cells (cells := group9_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, some w132, none, none, none, none, none,
  some w26, some w2, none, none, some w131, none, some w228, some w50, none, none, none, some w25,
  none, none, some w921, none, some w227, some w56, none, none, none, none, some w27, none,
  some w699, none, none, none, none, none, none, none, none, some w31, none, none,
  some w650, none, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, some w5908, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, some w245, some w275, none,
  none, none, none, none, none, some w51, some w15, some w258, some w289, some w913, some w124, some w88,
  none, none, none, some w158, some w111, some w1373, some w1158, some w881, some w123, some w93, none, none,
  none, none, some w563, some w986, some w3662, none, none, none, none, none, none, none,
  none, some w675, some w86, none, some w6153, some w1542, none, none, none, none, none, none,
  some w725, some w90, some w10290, some w2081, none, none, none, none, none, none, none, some w781,
  some w113, some w13175, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17426, none,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4548
]
private def group9_pathWords54 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 508224447265, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 508224447250, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 0, 508224446995,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265169255, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 27188110113, 31768290081, 0,
  0, 0, 0, 0, 0, 18630613554, 23211909906, 27188110098, 31768290066,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27188109843,
  31768289811, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27256304148, 31768289812, 0, 0, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 0, 41373960037, 43789879141, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 41391573078, 43789867126, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43789878631, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1985495331, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2585871719
]⟩

private def group9_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039048258063, group9_pathWords54, 3, [2, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group9_pathWords54.checked 18039048258063 = true from checked_of_cells (cells := group9_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, none, some w132, none, some w110, some w13, none, none,
  none, some w2, none, none, some w131, none, none, some w12, none, none, none, some w25,
  none, none, some w921, none, none, none, none, none, none, none, some w77, none,
  some w633, none, none, none, none, none, none, none, none, some w66, none, none,
  some w1910, none, none, none, none, none, none, none, some w74, none, some w812, none,
  none, none, none, none, none, none, none, some w81, some w11743, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w14, some w245, some w275, some w526,
  some w80, some w449, none, none, some w183, some w51, some w15, some w258, some w289, none, some w85, some w204,
  none, none, none, some w158, some w111, some w1373, some w1158, none, none, none, none, none,
  none, none, some w264, some w1571, some w2256, none, none, none, none, none, none, none,
  none, some w308, some w169, none, some w4004, some w2451, none, none, none, none, none, none,
  some w336, some w174, some w11497, some w1793, none, none, none, none, none, none, none, some w385,
  some w167, some w13161, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4750, none, some w1670, none, none, none, none, none,
  none, none, none, none, some w2434
]
private def group9_pathWords55 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 0, 508224447265, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 508224446995,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  508292636980, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 661982054245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982053735, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211909921, 27188110113, 31768290081, 36344969761,
  40926266145, 45507564593, 0, 0, 14049315234, 18630613554, 23211909906, 27188110098, 31768290066,
  0, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27188109843,
  31768289811, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27256299828, 31768289844, 0, 0, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 41376057189, 43506763621, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373878358, 43506751606, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43506763111, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371862, 0, 2585867350, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586002791
]⟩

private def group9_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039048258087, group9_pathWords55, 3, [5, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group9_pathWords55.checked 18039048258087 = true from checked_of_cells (cells := group9_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w3865, none, none, none, some w110, some w13, none, none,
  some w26, some w2, some w824, none, none, none, some w228, some w12, none, none, none, some w25,
  some w3557, none, none, none, some w227, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w944, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1844, some w2116, none, none, none, none, none,
  some w80, some w1334, none, none, some w1570, none, none, none, none, none, some w85, some w1358,
  none, none, none, none, none, none, none, none, some w123, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, some w17210, some w17235, none,
  none, none, none, none, some w2430, some w17950, none, none, some w23405, none, none, none,
  none, none, some w6860, some w4324, none, none, none, none, none, none, none, none,
  some w611, some w7300, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17741
]
private def group9_pathWords56 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390554945, 0, 0, 0, 654820260385,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 0, 0, 0,
  654820250530, 728121033490, 0, 0, 0, 298089816595, 371390554435, 0, 0,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434087473, 14049384993, 0, 0, 0, 0, 0,
  40926266145, 45506446113, 0, 0, 15729054738, 0, 0, 0, 0,
  0, 40926266130, 45506446098, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714630465, 983065921, 0, 0, 0, 0,
  0, 2556773153, 2844152881, 0, 0, 878086562, 0, 0, 0,
  0, 0, 2556773138, 2844152850, 0, 0, 0, 0, 0,
  0, 0, 0, 2557891603, 2844152851, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719241865
]⟩

private def group9_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039065035311, group9_pathWords56, 2, [0, 1, 2, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group9_pathWords56.checked 18039065035311 = true from checked_of_cells (cells := group9_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, none, some w2906, some w30968, none, none, some w13, none, none,
  none, some w10376, none, none, none, none, none, some w12, none, none, none, some w25,
  none, some w2005, some w30966, none, none, none, none, none, none, none, some w77, some w8678,
  some w30967, none, none, some w1781, none, none, none, none, none, some w66, some w1557, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1716, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2116, some w209, none, some w26971, some w6126, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1431, none, some w26970, some w5820, none, none, none, none, none,
  none, none, none, some w168, some w2389, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w9272, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23400, some w9095,
  none, some w6049, some w1499, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12472, none, some w1385, some w6052, none,
  none, none, none, none, none, none, none, some w11096, some w1788, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w24140
]
private def group9_pathWords57 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 444690740305, 509115249745, 0, 0,
  728121033505, 0, 0, 0, 288121915810, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 444690732355, 509115241795,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690739540,
  509115248980, 0, 0, 728121020980, 0, 0, 0, 0, 0,
  444690731845, 509115241285, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982041735, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 14049384993, 18630613537, 0, 28078912593, 32373879889, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 18631729683, 0, 28078904643,
  32373871939, 0, 0, 0, 0, 0, 0, 0, 0,
  27793170740, 31819702580, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373879126, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 849970769, 1164483105, 0, 1737073201, 2019902241,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164483107, 0,
  1737073171, 1988731411, 0, 0, 0, 0, 0, 0, 0,
  0, 1754931508, 2023366964, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023366998
]⟩

private def group9_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17764187128423, group9_pathWords57, 2, [0, 2, 3, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group9_pathWords57.checked 17764187128423 = true from checked_of_cells (cells := group9_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w1656, none, some w614, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w490,
  some w6553, none, none, some w67, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w489, some w342, some w14, some w3155, some w281, some w1375,
  some w2504, some w141, none, none, some w17, some w349, some w15, some w373, some w3062, none, none, some w142,
  none, none, none, some w1431, some w111, some w2597, some w27248, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, some w162, some w2174, none, none, none, none,
  none, some w752, some w9257, none, none, none, none, none, none, none, none, none,
  some w862, some w23, none, none, none, none, none, none, none, none, none, some w1053,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, some w850, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w7787
]
private def group9_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 509115323425, 0, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690731860,
  509115241300, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 15729054753, 18631729953, 23211909921, 28078986273, 32373953569, 36344965681,
  40926263841, 45507564321, 0, 0, 15729124674, 18631729938, 23211909906, 27793175874, 31819707714,
  0, 0, 45507564306, 0, 0, 0, 18631729683, 23211909651, 27793171539,
  31819703379, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 40926261540, 45506441508, 0, 0, 0, 0,
  0, 27793170741, 31819702581, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 1988731681,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023367510
]⟩

private def group9_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039065035543, group9_pathWords58, 3, [0, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group9_pathWords58.checked 18039065035543 = true from checked_of_cells (cells := group9_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, some w730, none, none, none, some w228, some w50, none, none, none, some w25,
  some w1589, none, none, none, some w227, some w56, none, none, none, none, some w27, none,
  some w401, none, none, none, none, none, none, none, none, some w31, some w944, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w342, some w14, none, none, none,
  none, none, none, none, some w1570, some w349, some w15, none, some w12932, some w913, some w124, some w88,
  none, none, none, some w1431, some w111, none, some w12931, some w881, some w123, some w93, none, none,
  none, none, some w1687, some w82, some w1672, some w1109, none, none, none, none, none, none,
  none, some w1816, some w86, none, none, none, none, none, none, none, none, none,
  some w725, some w90, none, none, none, none, none, none, none, none, none, some w781,
  some w113, some w2452, none, none, none, none, none, none, none, none, some w1576, some w114,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2202, some w23491, some w4310, none,
  none, none, none, none, none, none, none, some w23490, some w11076, none, none, none,
  none, none, none, none, none, none, some w14523
]
private def group9_pathWords59 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 0, 0, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361154255395, 0, 0,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18631729953, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 15729054738, 18631729938, 23211909906, 0, 32318428066,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 18631729683, 23211909651, 0,
  32318427811, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23229772308,
  27793175060, 31819706900, 36946712148, 0, 0, 0, 0, 0, 0,
  0, 28078973253, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43789866631, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070226, 1097374258, 1451860754, 0,
  0, 0, 0, 0, 0, 0, 0, 1097374243, 1451860499,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1451860500
]⟩

private def group9_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039065036303, group9_pathWords59, 3, [1, 2, 3, 4]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group9_pathWords59.checked 18039065036303 = true from checked_of_cells (cells := group9_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w4394, none, some w4199, none, some w110, some w13, none, none,
  none, some w2, some w4396, none, some w3562, none, none, some w12, none, none, none, some w25,
  none, none, some w3872, none, none, none, none, none, none, none, some w77, none,
  some w401, none, none, none, none, none, none, none, none, some w66, some w1557, none,
  some w4652, some w3332, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1716, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1844, some w2116, some w342, some w14, none, some w6918, some w526,
  some w80, some w1334, none, none, some w183, some w349, some w15, none, none, some w6484, some w85, some w1358,
  none, none, none, some w1431, some w111, none, none, some w7374, none, none, none, none,
  none, none, some w1968, some w168, some w2389, some w1109, some w7942, some w5599, none, none, none, none,
  none, some w2332, some w169, some w10208, some w4806, some w5052, none, none, none, none, none, none,
  some w336, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, some w2548, none, none, none, none, none, none, none, none, some w1904, some w161,
  none, none, none, none, none, none, none, none, none, some w1998, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1640, none, some w1499, none, some w2430, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w24115, none, some w8429, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2434
]
private def group9_pathWords60 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361627223905, 0, 517982078305, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 361760323090, 0, 517983196690, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 517981955395,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517983049300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 509115241285, 0, 654815961925, 728120763205, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982041735, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434087473, 14049384993, 18631729953, 23211909921, 0, 32318437921, 36344969761,
  40926266145, 45506446113, 0, 0, 14049315234, 18631729938, 23211909906, 0, 0,
  36946859538, 40926266130, 45506446098, 0, 0, 0, 18631729683, 23211909651, 0,
  0, 36945618243, 0, 0, 0, 0, 0, 0, 23229767988,
  27793170740, 31819702580, 36946712148, 40925997620, 45507547700, 0, 0, 0, 0,
  0, 28078904133, 32373871429, 36340671301, 40925995845, 45507547973, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43506751111, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877608, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751113, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1451860769, 0, 2019902241,
  0, 2556773153, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2019631941, 0, 2557875013, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586002791
]⟩

private def group9_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039065036327, group9_pathWords60, 3, [0, 4, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group9_pathWords60.checked 18039065036327 = true from checked_of_cells (cells := group9_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, some w2691, none, none, none, none, none,
  some w26, some w2, some w4016, none, some w422, none, some w228, some w50, none, none, none, some w25,
  some w3077, none, some w2614, none, some w227, some w56, none, none, none, none, some w27, none,
  some w265, none, none, none, none, none, none, none, none, some w31, some w944, none,
  some w2700, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w342, some w14, none, some w1503, some w4162,
  none, none, none, none, some w1570, some w349, some w15, none, some w12932, some w607, some w124, some w88,
  none, none, none, some w1431, some w111, none, some w12931, some w3994, some w123, some w93, none, none,
  none, none, some w1687, some w82, some w1672, some w1143, some w4369, some w546, none, none, none, none,
  none, some w1816, some w86, some w4354, some w564, some w8636, none, none, none, none, none, none,
  some w725, some w90, none, none, none, none, none, none, none, none, none, some w781,
  some w113, some w2452, none, none, none, none, none, none, none, none, some w1576, some w114,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w14523, none, some w1685, none, none, none,
  none, none, none, none, none, none, some w11109
]
private def group9_pathWords61 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 517982086465, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361102805410, 0, 517983327250, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361090352995, 0, 517981947235,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517981943380, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 654818550085, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18631729953, 23211909921, 0, 32373957953, 36945749313,
  0, 0, 0, 0, 15729054738, 18631729938, 23211909906, 0, 32318428066,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 18631729683, 23211909651, 0,
  32318427811, 36945610083, 40926265635, 45507564563, 0, 0, 0, 0, 23229772308,
  27793175060, 31819706900, 36945606228, 40926159380, 45507555860, 0, 0, 0, 0,
  0, 28078973253, 32373940549, 36343259461, 40926126405, 45506306373, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43789866631, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1451860500, 0, 2023371284, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2019762501
]⟩

private def group9_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039065039375, group9_pathWords61, 3, [3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group9_pathWords61.checked 18039065039375 = true from checked_of_cells (cells := group9_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w974, none, some w59, none, some w614, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w265, none, none, none, none, none, none, none, none, some w4, some w198, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, none, some w15101, some w188,
  some w79, some w41, none, none, some w17, some w349, some w15, none, some w254, none, none, none,
  none, none, none, some w1431, some w111, none, some w2674, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, some w1143, none, some w165, none, none, none, none,
  none, some w671, some w21, none, some w160, some w2084, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9095,
  some w1640, none, some w850, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2281, none, some w515, none, none, none,
  none, none, none, none, none, none, some w3377
]
private def group9_pathWords62 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361491887665, 0, 517983327265, 0, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517981943380, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 0, 32318433841, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 32373957954,
  0, 0, 0, 0, 0, 0, 18631729683, 23211909651, 0,
  32373884259, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 36945606228, 0, 45507555620, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 40926122565, 45506302533, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164483105, 1451860769, 0, 1988731681,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1451860772, 0, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2019758661
]⟩

private def group9_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039065039383, group9_pathWords62, 3, [0, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group9_pathWords62.checked 18039065039383 = true from checked_of_cells (cells := group9_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, some w137, none, none, none, none, none, none, none,
  some w26, some w2, some w136, none, none, none, some w228, some w50, none, none, none, some w25,
  some w744, none, none, none, some w227, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w944, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w342, some w2535, none, none, none,
  none, none, none, none, some w1570, some w349, some w2592, none, none, none, none, none,
  none, none, none, some w1431, some w9216, none, none, none, none, none, none, none,
  none, none, some w1687, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17210, some w17235, some w6387,
  some w1640, none, none, none, none, none, none, none, some w23471, some w9973, some w4310, none,
  none, none, none, none, none, none, none, some w17276, some w11076, none, none, none,
  none, none, none, none, none, none, some w14523
]
private def group9_pathWords63 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 362514326305, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 0, 0, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18631729953, 22658261793, 0, 0, 0,
  0, 0, 0, 0, 15729054738, 18631729938, 22658261778, 0, 0,
  0, 0, 0, 0, 0, 0, 18631729683, 22658261523, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23229772308,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714630465, 983065921, 1183425313, 1451860769, 0, 0,
  0, 0, 0, 0, 0, 983065618, 1183425298, 1451860754, 0,
  0, 0, 0, 0, 0, 0, 0, 1183425043, 1451860499,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1451860500
]⟩

private def group9_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039065043471, group9_pathWords63, 2, [0, 1, 2, 3, 4]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group9_pathWords63.checked 18039065043471 = true from checked_of_cells (cells := group9_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch24 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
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
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, some w19379, some w845, some w19527, none, some w228, some w50, none, none, none, some w25,
  some w30285, some w1527, some w30811, none, some w227, some w56, none, none, none, none, some w27, none,
  some w19526, some w311, some w19796, none, none, none, none, none, none, some w31, some w944, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1570, some w349, none, none, some w12932, none, some w124, none,
  none, none, none, some w1431, none, none, some w12931, none, some w123, none, none, none,
  none, none, none, none, some w1672, none, some w928, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w113, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w23473, some w23533, none, none,
  some w2427, none, some w398, none, none, none, none, some w23532, none, none, some w6052, none,
  some w611, none, none, none, none, none, none, none, some w1685, none, some w7807, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4548
]
private def group10_pathWords0 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361169984050, 434890119730, 486495787570, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361169984035, 434890119715, 486495787555,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  486181275220, 591147398740, 662265366100, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15729054738, 18631729938, 0, 0, 32318428066,
  0, 40926265650, 0, 0, 0, 0, 18631729683, 0, 0,
  32318427811, 0, 40926265635, 0, 0, 0, 0, 0, 0,
  0, 31819706900, 0, 41391584852, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983066386, 1164472626, 0, 0,
  1988731666, 0, 2557891602, 0, 0, 0, 0, 1164472611, 0,
  0, 1988731411, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 2023371284, 0, 2585884244, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2585871719
]⟩

private def group10_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039065068047, group10_pathWords0, 2, [1, 2, 3, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group10_pathWords0.checked 18039065068047 = true from checked_of_cells (cells := group10_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w30316, some w3182, none, some w2697, some w32025, some w13, none, none,
  none, none, some w30313, some w11665, some w30808, none, none, some w12, none, none, none, some w25,
  none, none, some w30805, some w2512, some w32018, none, none, none, none, none, some w77, none,
  some w19526, some w9460, some w32021, none, none, none, none, none, none, some w66, some w1557, none,
  none, some w32968, none, none, none, none, none, none, some w74, none, none, some w2406,
  none, none, none, none, none, none, none, some w81, some w1716, some w32966, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1844, some w2116, some w209, some w1282, none, none, none,
  some w80, some w1334, none, none, some w183, some w26141, some w14955, none, none, none, some w85, some w1358,
  none, none, none, some w1431, some w111, none, none, none, some w4812, some w29030, none, none,
  none, none, some w1968, some w168, some w2389, some w2296, some w11505, some w30013, none, none, none, none,
  none, some w2332, some w169, some w10232, some w28537, some w30016, none, none, none, none, none, none,
  some w336, some w174, some w3164, some w3176, none, none, none, none, none, none, none, some w385,
  some w28533, some w30009, none, none, none, none, none, none, none, none, some w1904, some w161,
  none, none, none, none, none, none, none, none, none, some w1998
]
private def group10_pathWords1 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 361627223665, 434918561905, 0, 591131858545, 662016714865,
  728121033505, 0, 0, 0, 0, 361607104930, 434917312930, 486209391010, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 486045934915,
  591129961795, 661986501955, 0, 0, 0, 0, 0, 371390554420, 0,
  486181275220, 591131670100, 662013707860, 0, 0, 0, 0, 0, 0,
  444690731845, 509115241285, 0, 0, 728105034565, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 728115590230, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982041735, 728103137815, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434087473, 14049384993, 18630613537, 23211909681, 0, 0, 0,
  40926266145, 45506446113, 0, 0, 14049315234, 18009721250, 22600452514, 0, 0,
  0, 40926266130, 45506446098, 0, 0, 0, 18631729683, 23211909651, 0,
  0, 0, 41374147907, 43511211331, 0, 0, 0, 0, 23229767988,
  27793170740, 31819702580, 36945622612, 41375856212, 45506564660, 0, 0, 0, 0,
  0, 28078904133, 32373871429, 36945729381, 40910267205, 45506564933, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40920822870, 45507228758, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 40908370455, 45506446103, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877608, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751113
]⟩

private def group10_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17764187161127, group10_pathWords1, 3, [9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group10_pathWords1.checked 17764187161127 = true from checked_of_cells (cells := group10_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells2 : List (Option (WordWitness 10)) := [
  none, none, some w166, some w697, none, none, some w30829, some w2402, some w32029, none, none, none,
  some w5600, none, some w30276, some w3867, some w30828, none, none, some w50, none, none, none, some w25,
  some w30275, some w2996, none, some w2560, some w32009, some w56, none, none, none, none, some w5058, none,
  some w15569, some w426, some w15678, none, none, none, none, none, none, some w4841, some w19560, none,
  none, some w13494, none, none, none, none, none, none, some w4853, none, none, some w457,
  none, none, none, none, none, none, none, some w4856, some w19783, some w15774, none, none,
  none, none, none, none, none, none, some w5352, none, none, none, none, none,
  none, none, none, none, none, some w5629, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w25932, some w209, some w1282, none, none, none,
  some w4813, some w29074, none, none, some w25905, some w26114, some w14951, none, none, none, some w124, some w88,
  none, none, none, some w1431, some w111, none, none, none, some w123, some w93, none, none,
  none, none, some w563, some w5537, some w27247, some w1522, some w1226, some w19303, none, none, none, none,
  none, some w675, some w27246, some w1218, some w15291, some w739, none, none, none, none, none, none,
  some w725, some w5834, some w761, some w1434, none, none, none, none, none, none, none, some w781,
  some w15290, some w13257, none, none, none, none, none, none, none, none, some w28669, some w6508,
  none, none, none, none, none, none, none, none, none, some w29049
]
private def group10_pathWords2 : PathTable 10 := ⟨#[
  0, 0, 217592587585, 298089816625, 0, 0, 494635869505, 591132058945, 662020056385,
  0, 0, 0, 211617810850, 0, 361103788450, 434885855650, 494262454690, 0,
  0, 728121033010, 0, 0, 0, 298089816595, 361090352755, 434885007475, 0,
  591129761395, 661983160435, 728121032995, 0, 0, 0, 0, 371390554900, 0,
  494234338900, 591129704020, 661982250580, 0, 0, 0, 0, 0, 0,
  444690739525, 509115248965, 0, 0, 728105165125, 0, 0, 0, 0,
  0, 0, 517982065750, 0, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591131657575, 662013499015, 728103129655, 0, 0,
  0, 0, 0, 0, 0, 0, 662013499000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696611334025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 13599532353, 18630613537, 23211909681, 0, 0, 0,
  41376245057, 43544765761, 0, 0, 13226117538, 17506404770, 22568995234, 0, 0,
  0, 40926265650, 45507564562, 0, 0, 0, 18631729683, 23211909651, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793171220, 31819703060, 36945753684, 41373890132, 45506572820, 0, 0, 0, 0,
  0, 27793170757, 31819702597, 36945606501, 40910397765, 45507354949, 0, 0, 0,
  0, 0, 0, 32373871702, 36945728598, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 40908362295, 45506445623, 0,
  0, 0, 0, 0, 0, 0, 0, 41375843688, 43538208376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43538208393
]⟩

private def group10_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17764187259407, group10_pathWords2, 3, [9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group10_pathWords2.checked 17764187259407 = true from checked_of_cells (cells := group10_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w30312, some w1981, some w4196, some w107, some w4037, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w15569, some w426, some w15678, none, none, none, none, none, none, some w4, some w198, none,
  none, some w3739, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, some w247, some w3331, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w342, none, none, some w15101, some w1375,
  some w418, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w484, some w1522, some w1226, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w115,
  some w3675, none, none, none, none, none, none, none, none, none, some w348, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w14484,
  none, none, some w850, some w751, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, some w6063, some w17661, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w12562, some w8427, none, none, none, none, none, none, none,
  none, none, some w5222
]
private def group10_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361491883825, 434910103345, 496765391905, 591152960545, 662356513825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  494234338900, 591129704020, 661982250580, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 728105161285, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728103133495, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18631729953, 0, 0, 32318433841, 36344965681,
  41397146657, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 31819706660, 36945753684, 41373890132, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40908366135, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164473121, 0, 0, 1988731681,
  2271560241, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 2309191252, 2556899620, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2253660471, 2556772919, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586985832
]⟩

private def group10_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039065166359, group10_pathWords3, 2, [0, 3, 6, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group10_pathWords3.checked 18039065166359 = true from checked_of_cells (cells := group10_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w30318, some w994, some w30830, none, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w15569, some w426, some w15678, none, none, none, none, none, none, some w66, some w1557, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1716, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1844, some w2116, some w342, some w14, none, some w6918, some w526,
  some w80, some w1334, none, none, some w183, some w349, some w15, some w1725, some w27072, none, some w85, some w1358,
  none, none, none, some w1431, some w111, none, none, none, none, none, none, none,
  none, none, some w1968, some w168, some w2389, some w1522, some w1226, some w29005, none, none, none, none,
  none, some w2332, some w169, some w1218, some w28655, none, none, none, none, none, none, none,
  some w336, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, some w2548, none, none, none, none, none, none, none, none, some w1904, some w161,
  none, none, none, none, none, none, none, none, none, some w1998, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w14484,
  none, none, some w1499, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w1788
]
private def group10_pathWords4 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361706854945, 434923674145, 495085722145, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  494234338900, 591129704020, 661982250580, 0, 0, 0, 0, 0, 0,
  444690731845, 509115241285, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982041735, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434087473, 14049384993, 18631729953, 23211909921, 0, 32318437921, 36344969761,
  40926266145, 45506446113, 0, 0, 14049315234, 18631729938, 23211909906, 27182729634, 30942857634,
  0, 40926266130, 45506446098, 0, 0, 0, 18631729683, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23229767988,
  27793170740, 31819702580, 36945753684, 41373890132, 43506959956, 0, 0, 0, 0,
  0, 28078904133, 32373871429, 36945606501, 41373890661, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43506751111, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877608, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751113, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164473121, 0, 0, 2019902241,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023366964
]⟩

private def group10_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039065166375, group10_pathWords4, 3, [0, 3, 6]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group10_pathWords4.checked 18039065166375 = true from checked_of_cells (cells := group10_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w30336, some w7446, some w30841, none, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  some w30335, some w322, some w30840, none, none, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, some w1557, some w967,
  some w32000, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1716, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2116, none, some w26397, some w2251, some w27100, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1120, some w1789, some w27101, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2332, some w169, none, none, none, none, none, none, none, none, none,
  some w336, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w11042, none,
  some w23743, some w6049, some w1499, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w11076, some w1385, some w6052, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w17392, some w4542, none, none, none, none, none,
  none, none, none, none, some w23965
]
private def group10_pathWords5 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 362765984305, 434991899185, 499668066865, 0, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 362765984275, 434991899155, 499668066835,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 509115241285, 591129692005, 661982050405, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982041735, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 14049384993, 0, 22672874017, 27186993697, 31229254177, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 22675038739, 27186993699,
  31229254179, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 28078904133, 32373871429, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 880319009, 0, 1451705121, 1737073201, 2019902241,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1451860499,
  1737073171, 1988731411, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1754932037, 2023367493, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 1949477254
]⟩

private def group10_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17764187390503, group10_pathWords5, 2, [0, 2, 4, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group10_pathWords5.checked 17764187390503 = true from checked_of_cells (cells := group10_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w24, some w30138, some w2131, none, none, none, none, some w110, some w13, none, none,
  none, some w2130, none, none, none, none, none, some w12, none, none, none, some w10379,
  none, none, none, none, none, none, none, none, none, none, some w30466, some w1162,
  some w30856, none, none, none, none, none, none, none, none, some w66, some w1557, none,
  none, none, none, none, none, none, none, none, some w74, some w1245, some w31997, none,
  none, none, none, none, none, none, none, some w81, some w1716, none, none, none,
  none, none, none, none, none, none, some w31996, none, none, none, none, none,
  none, none, none, none, none, some w32330, none, none, none, none, none, none,
  none, none, none, none, none, some w1844, some w2116, some w342, some w3973, some w302, some w3977, some w526,
  some w80, some w1334, none, none, some w25940, some w349, some w4143, some w303, some w5002, none, some w85, some w1358,
  none, none, none, some w1431, some w11306, some w1121, some w11348, none, none, none, none, none,
  none, none, some w1968, some w168, some w2389, none, none, none, none, none, none, none,
  none, some w2332, some w169, none, none, none, none, none, none, none, none, none,
  some w336, some w174, some w2762, some w28984, none, none, none, none, none, none, none, some w1521,
  some w167, some w2548, none, none, none, none, none, none, none, none, some w1904, some w28982,
  none, none, none, none, none, none, none, none, none, some w1998, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w8388, some w11096, some w1788, none, none, none,
  none, none, none, none, none, some w17392, some w4542, none, none, none, none, none,
  none, none, none, none, some w4750
]
private def group10_pathWords6 : PathTable 10 := ⟨#[
  0, 182946518065, 224804772385, 298341475105, 0, 0, 0, 0, 654820260385,
  728121033505, 0, 0, 0, 298341475090, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298341474835, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 375417086260, 435815063860,
  504266105140, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 509115241285, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 661982041990, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982041735, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041960, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108021385,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434087473, 14049384993, 18631729953, 23463568161, 27238441761, 31516631841, 36344969761,
  40926266145, 45506446113, 0, 0, 14050298274, 18631729938, 23463568146, 27238441746, 31516631826,
  0, 40926266130, 45506446098, 0, 0, 0, 18631729683, 23463567891, 27238441491,
  31516631571, 0, 0, 0, 0, 0, 0, 0, 23229767988,
  27793170740, 31819702580, 0, 0, 0, 0, 0, 0, 0,
  0, 28078904133, 32373871429, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373877622, 43506751366, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 43506751111, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877608, 43506751336,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751113, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1451860532, 1754931508, 2023366964, 0, 0, 0, 0, 0, 0,
  0, 0, 1754932037, 2023367493, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371862
]⟩

private def group10_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039065559591, group10_pathWords6, 3, [3, 4, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group10_pathWords6.checked 18039065559591 = true from checked_of_cells (cells := group10_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w1363, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w215, none, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w2747, some w15101, some w1375,
  some w2604, some w283, none, none, some w17, some w349, some w15, none, none, none, some w267, none,
  none, none, none, some w1431, some w111, none, some w2671, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, some w1587, some w1130, none, none, none, none,
  none, some w671, some w21, none, some w1160, none, none, none, none, none, none, none,
  some w96, some w23, none, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w850, none, some w193, some w4320, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2113, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2164
]
private def group10_pathWords7 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508218218545, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 661982312020, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27181881393, 32318433841, 36344965681,
  41398195233, 43896951841, 0, 0, 15729124674, 18631729938, 23211909906, 0, 0,
  0, 41398265154, 0, 0, 0, 0, 18631729683, 23211909651, 0,
  31763638659, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 41373894501, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1988731681,
  0, 2557891617, 2743489569, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553431399, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067657
]⟩

private def group10_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039073423895, group10_pathWords7, 3, [0, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group10_pathWords7.checked 18039073423895 = true from checked_of_cells (cells := group10_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, some w132, none, none, none, none, none,
  some w26, some w2, none, none, some w131, none, some w228, some w50, none, none, none, some w25,
  none, none, some w921, none, some w227, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w944, none,
  some w650, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w342, some w14, some w245, some w3061, none,
  none, none, none, none, some w1570, some w349, some w15, some w258, some w708, some w913, some w124, some w88,
  none, none, none, some w1431, some w111, some w1373, some w2020, some w881, some w123, some w93, none, none,
  none, none, some w1687, some w82, some w1672, none, none, none, none, none, none, none,
  none, some w1816, some w86, none, some w6153, some w1542, none, none, none, none, none, none,
  some w725, some w90, some w1873, none, none, none, none, none, none, none, none, some w781,
  some w113, some w2452, none, none, none, none, none, none, none, none, some w1576, some w114,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6052, none,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4548
]
private def group10_pathWords8 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 508224447265, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 508224447250, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 0, 508224446995,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 662265169765, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18631729953, 23211909921, 27188110113, 31764027937, 0,
  0, 0, 0, 0, 15729054738, 18631729938, 23211909906, 27188110098, 31764027954,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 18631729683, 23211909651, 27188109843,
  31764027939, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23229772308,
  27793175060, 31819706900, 0, 0, 0, 0, 0, 0, 0,
  0, 28078973253, 32373940549, 0, 41373960037, 43789879141, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 41391573110, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43789866631, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1988731411, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2585871719
]⟩

private def group10_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039081812495, group10_pathWords8, 3, [2, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group10_pathWords8.checked 18039081812495 = true from checked_of_cells (cells := group10_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, none, some w132, none, some w110, some w13, none, none,
  none, some w2, none, none, some w131, none, none, some w12, none, none, none, some w25,
  none, none, some w921, none, none, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, some w1557, none,
  some w1910, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1716, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1844, some w2116, some w342, some w14, some w245, some w6918, some w526,
  some w80, some w1334, none, none, some w183, some w349, some w15, some w258, some w708, none, some w85, some w1358,
  none, none, none, some w1431, some w111, some w1373, some w2020, none, none, none, none, none,
  none, none, some w1968, some w168, some w2389, none, none, none, none, none, none, none,
  none, some w2332, some w169, none, some w4004, some w2451, none, none, none, none, none, none,
  some w336, some w174, some w3678, none, none, none, none, none, none, none, none, some w385,
  some w167, some w2548, none, none, none, none, none, none, none, none, some w1904, some w161,
  none, none, none, none, none, none, none, none, none, some w1998, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1499, none, some w2430, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2434
]
private def group10_pathWords9 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 0, 508224447265, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 508224446995,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 509115241285, 0, 661982054245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982041735, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434087473, 14049384993, 18631729953, 23211909921, 27188110113, 32318437921, 36344969761,
  40926266145, 45506446113, 0, 0, 14049315234, 18631729938, 23211909906, 27188110098, 31764027954,
  0, 40926266130, 45506446098, 0, 0, 0, 18631729683, 23211909651, 27188109843,
  31764027939, 0, 0, 0, 0, 0, 0, 0, 23229767988,
  27793170740, 31819702580, 0, 0, 0, 0, 0, 0, 0,
  0, 28078904133, 32373871429, 0, 41376057189, 43506763621, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373878390, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43506751111, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877608, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751113, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2019902241,
  0, 2556773153, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586002791
]⟩

private def group10_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039081812519, group10_pathWords9, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group10_pathWords9.checked 18039081812519 = true from checked_of_cells (cells := group10_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, none, none, none, some w228, some w50, none, none, none, some w25,
  none, none, none, none, some w227, some w56, none, none, none, none, some w27, none,
  some w699, none, none, none, none, none, none, none, none, some w31, some w944, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, some w13425, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w342, some w14, none, some w275, none,
  none, none, none, none, some w1570, some w349, some w15, some w8494, some w289, some w913, some w124, some w88,
  none, none, none, some w1431, some w111, some w7871, some w1158, some w881, some w123, some w93, none, none,
  none, none, some w1687, some w986, some w1672, none, none, none, none, none, none, none,
  none, some w1816, some w86, none, none, none, none, none, none, none, none, none,
  some w725, some w90, some w4811, some w2081, none, none, none, none, none, none, none, some w781,
  some w113, some w29200, none, none, none, none, none, none, none, none, some w1576, some w114,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3644, none, none, none,
  none, none, some w398, some w4324, none, none, none, none, none, none, none, none,
  some w611, some w7300, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1992
]
private def group10_pathWords10 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 0, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157735, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18631729953, 23211909921, 0, 31768290081, 0,
  0, 0, 0, 0, 15729054738, 18631729938, 23211909906, 27788579746, 31768290066,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 18631729683, 23211909651, 27788579491,
  31768289811, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23229772308,
  27256304148, 31819706900, 0, 0, 0, 0, 0, 0, 0,
  0, 28078973253, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 41373948022, 43789867126, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43789867111, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983061522, 0, 0, 0,
  0, 0, 2557891602, 2844152850, 0, 0, 0, 0, 0,
  0, 0, 0, 2557891603, 2844152851, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866697
]⟩

private def group10_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039098589711, group10_pathWords10, 3, [1, 2, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group10_pathWords10.checked 18039098589711 = true from checked_of_cells (cells := group10_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, none, some w1328, some w614, some w11, none, none,
  some w26, some w2, some w285, none, none, some w1044, some w228, some w50, none, none, none, some w25,
  some w8010, none, none, some w2694, some w227, some w0, none, none, none, none, some w27, none,
  none, none, none, some w461, none, none, none, none, none, some w31, none, none,
  none, some w32530, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w794, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, none, none, none, none, none, some w1375,
  some w79, some w41, none, none, none, none, none, none, none, some w913, some w124, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, some w12442, none, none,
  none, none, none, some w751, some w193, some w2664, none, none, none, none, none, none,
  none, some w894, some w398, some w1760, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w12593, some w2529, none, none, none, none, none, none, none, none,
  none, some w4757
]
private def group10_pathWords11 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 0, 581519424145, 654820256305,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 0, 581519383090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 371390555155, 0, 0,
  581519452435, 654820250275, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700685322085, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 0, 0, 0, 0, 0, 36344965681,
  40926265905, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609646737, 0, 0, 0, 0, 0,
  2271560241, 2557891617, 2844222785, 0, 0, 0, 0, 0, 0,
  0, 2271559986, 2557891602, 2844222786, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2435077752,
  2719241848, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2722457481
]⟩

private def group10_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039266361887, group10_pathWords11, 2, [0, 1, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group10_pathWords11.checked 18039266361887 = true from checked_of_cells (cells := group10_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w3865, none, none, some w1733, some w110, some w13, none, none,
  some w26, some w2, some w824, none, none, some w1559, some w228, some w12, none, none, none, some w25,
  some w3557, none, none, some w1327, some w227, some w56, none, none, none, none, some w27, none,
  none, none, none, some w461, none, none, none, none, none, some w31, none, none,
  none, some w32396, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w1406, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, none, none, none, none, some w526,
  some w80, some w449, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w881, some w123, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, some w12452, none,
  none, none, none, some w250, some w2163, some w2664, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1295,
  some w611, some w5795, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w10023, some w2529, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group10_pathWords12 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390554945, 0, 0, 581519485585, 654820260385,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 0, 0, 581519517970,
  654820250530, 728121033490, 0, 0, 0, 298089816595, 371390554435, 0, 0,
  581519383075, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 696658790245, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726154892920, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 0, 0, 0, 0, 36344969761,
  40926266145, 45507564593, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 878082193, 0, 0, 0, 0,
  2271560481, 2557891633, 2844222785, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271559971, 2557891603, 2844222787, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2436126328,
  2719241848, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group10_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039266361903, group10_pathWords12, 2, [0, 2, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group10_pathWords12.checked 18039266361903 = true from checked_of_cells (cells := group10_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, some w4636, none, none, none, none, none, none,
  some w26, some w2, none, some w477, none, some w1044, some w228, some w50, none, none, none, some w25,
  none, some w4635, none, some w1327, some w227, some w56, none, none, none, none, some w27, some w490,
  none, some w19641, some w4424, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w19849,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w209, some w14, some w2252, some w5549, some w11413,
  some w2504, some w141, none, none, none, some w683, some w15, some w10155, some w851, some w5266, some w124, some w142,
  none, none, none, some w678, some w111, none, some w2443, some w881, some w123, some w93, none, none,
  none, none, some w563, some w82, some w27193, some w5265, some w684, some w1276, none, none, none, none,
  none, some w752, some w86, none, none, some w1203, none, none, none, none, none, none,
  some w862, some w90, none, some w19108, none, none, none, none, none, none, none, some w1053,
  some w113, some w29066, none, none, none, none, none, none, none, none, some w1129, some w6180,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2800, none, none, none, some w1295,
  some w611, none, none, none, none, none, none, none, none, some w4971, some w6068, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17596
]
private def group10_pathWords13 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 444690740545, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690813970, 0, 581519383090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 444690732115, 0,
  581519383075, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444690731860,
  0, 581518403860, 654820221460, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 696678193270, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630613537, 23211909921, 27793175873, 32373880129, 36344900241,
  40926263841, 45507564321, 0, 0, 0, 18630611250, 23211909906, 27792590130, 32373953554,
  36344932626, 40926265650, 45507564306, 0, 0, 0, 18630611235, 23211909651, 0,
  31763569187, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 31762589972, 36344930836, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27793170741, 32373940549, 0, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32373871446, 36946711638, 0, 43843164278, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41391572327, 43542387079, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 45384685176,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413203, 0,
  0, 0, 2271559971, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 2271556116, 2557891348, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2435012216
]⟩

private def group10_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039266362127, group10_pathWords13, 3, [2, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 42
  validPaths := (show group10_pathWords13.checked 18039266362127 = true from checked_of_cells (cells := group10_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w1328, some w614, some w11, none, none,
  none, some w2, none, none, none, none, none, some w1103, none, none, none, some w25,
  none, none, none, some w2694, none, some w0, none, none, none, none, some w7, some w490,
  none, some w5897, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w7502,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w209, some w14, none, some w281, some w1375,
  some w2504, some w141, none, none, some w1268, some w683, some w15, some w7873, none, some w5266, none, some w142,
  none, none, none, some w678, some w111, some w8495, some w7342, none, some w16, some w92, none, none,
  none, none, some w1320, some w22, some w7881, none, some w162, some w365, none, none, none, none,
  none, some w752, some w21, none, none, some w1203, none, none, none, none, none, none,
  some w862, some w23, none, none, none, none, none, none, none, none, none, some w1053,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w1129, some w6180,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2067, some w772, some w2437, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17596, some w6864, none, none, none, none, none, none, none, none,
  none, some w7283
]
private def group10_pathWords14 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 581519424145, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 700507972930, 0, 0, 0, 298089816595, 0, 0, 0,
  581519452435, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690731860,
  0, 581518922020, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 701491157110, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630613537, 23211909921, 0, 32373953569, 36344965681,
  40926263841, 45507564321, 0, 0, 13313205570, 18630611250, 23211909906, 27792586050, 0,
  36344932626, 0, 45507564306, 0, 0, 0, 18630611235, 23211909651, 27792581715,
  31763638547, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 31763108132, 0, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793170741, 32373936709, 0, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32373871446, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 45384685176,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2309182497, 2557891361, 2844222769, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2435012216,
  2719176312, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2721408905
]⟩

private def group10_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039266362135, group10_pathWords14, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group10_pathWords14.checked 18039266362135 = true from checked_of_cells (cells := group10_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, none, none, some w1733, some w110, some w13, none, none,
  none, some w2, none, none, none, some w1559, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w1495, none, none, none, none, some w77, some w490,
  none, none, none, some w10459, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1406, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w209, some w14, none, some w3980, some w526,
  some w80, some w141, none, none, some w1898, some w10117, some w15, none, some w4151, some w5266, some w85, some w142,
  none, none, none, some w678, some w111, none, none, none, none, some w11552, none, none,
  none, none, some w2593, some w168, some w1322, none, none, some w1588, none, none, none, none,
  none, some w752, some w169, none, none, some w1203, none, none, none, none, none, none,
  some w862, some w174, none, none, none, none, none, none, none, none, none, some w1053,
  some w167, some w2349, none, none, none, none, none, none, none, none, some w1129, some w6180,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, some w17194, none, some w14480,
  none, none, none, none, none, some w2437, none, none, none, some w2799, none, none,
  none, none, none, some w2207, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3139
]
private def group10_pathWords15 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 0, 0, 581519485585, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 581519517970,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 696213005635, 0, 0, 0, 0, 371390554420, 444690731860,
  0, 0, 0, 696213005620, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 726154892920, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630613537, 23211909921, 0, 31763671697, 36344969761,
  40926266145, 45507564321, 0, 0, 14049315090, 18075846930, 23211909906, 0, 31763704082,
  36344932626, 40926266130, 45507564306, 0, 0, 0, 18630611235, 23211909651, 0,
  0, 0, 0, 43513312851, 0, 0, 0, 0, 23211872820,
  27793170740, 32373871444, 0, 0, 43513312852, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 0, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 45384680807, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 45384685176,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 592869521, 0, 1129740433, 0, 0, 0,
  0, 0, 2844222769, 0, 0, 0, 1164413202, 0, 0,
  0, 0, 0, 2844222770, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844222772
]⟩

private def group10_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039266362151, group10_pathWords15, 3, [0, 1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group10_pathWords15.checked 18039266362151 = true from checked_of_cells (cells := group10_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, none, some w1558, some w1328, some w614, some w11, none, none,
  none, some w2, none, none, some w1117, none, none, some w1103, none, none, none, some w25,
  some w8664, none, some w8038, some w2694, none, some w0, none, none, none, none, some w7, none,
  some w401, none, none, some w461, none, none, none, none, none, some w4, none, some w31369,
  some w8720, some w1177, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w32531, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1739, some w209, some w14, none, some w18497, some w1375,
  some w79, some w41, none, none, some w1268, some w683, some w15, none, none, some w1693, none, none,
  none, none, none, some w14905, some w111, none, some w7342, some w18719, some w16, some w92, none, none,
  none, none, some w1320, some w22, some w2890, some w27727, some w18891, some w1506, none, none, none, none,
  none, some w1479, some w21, some w18606, some w1709, some w1676, none, none, none, none, none, none,
  some w1502, some w23, none, none, none, none, none, none, none, none, none, some w1467,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w1505, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, some w4317, some w14741, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4755, some w427, none, none, none, none, none, none, none, none,
  none, some w25111
]
private def group10_pathWords16 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 0, 517983061345, 581519424145, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  0, 700507972930, 0, 0, 0, 298089816595, 361491887635, 0, 517982148115,
  581519452435, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690797125, 0, 581458080325, 654816027205, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700689291655, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13494548625, 18630613537, 23211909921, 0, 32373884257, 36344965681,
  40926265905, 45507564577, 0, 0, 13313205570, 18630611250, 23211909906, 0, 0,
  36946666818, 0, 0, 0, 0, 0, 17894503955, 23211909651, 0,
  31763638547, 36945810963, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 32373872212, 36341130020, 40926001700, 45507547940, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 36340736581, 40925999685, 45507547717, 0, 0, 0,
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
  0, 0, 0, 0, 2309165637, 2557874757, 2719582053, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586973816,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067545
]⟩

private def group10_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039266362903, group10_pathWords16, 3, [4, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group10_pathWords16.checked 18039266362903 = true from checked_of_cells (cells := group10_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w4394, none, some w4199, some w1733, some w110, some w13, none, none,
  none, some w2, some w4396, none, some w3562, some w1559, none, some w12, none, none, none, some w25,
  none, none, some w3872, none, none, some w1495, none, none, none, none, some w77, none,
  some w401, none, none, some w461, none, none, none, none, none, some w66, none, some w31368,
  some w4652, some w3332, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w32399, none, none,
  none, none, none, none, none, none, some w94, some w1406, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2591, none, some w209, some w14, none, some w8523, some w526,
  some w80, some w449, none, none, some w1898, some w6889, some w15, none, some w4151, some w6484, some w85, some w204,
  none, none, none, some w678, some w111, none, none, some w7374, none, none, none, none,
  none, none, some w2593, some w168, some w2890, some w27726, some w7942, some w5599, none, none, none, none,
  none, some w3393, some w169, some w10208, some w4806, some w5052, none, none, none, none, none, none,
  some w3400, some w174, none, none, none, none, none, none, none, none, none, some w2811,
  some w167, some w2349, none, none, none, none, none, none, none, none, some w2761, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2111, some w8429, some w14741, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4755, some w1595, none, none, none, none, none, none, none, none,
  none, some w24980
]
private def group10_pathWords17 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361627223905, 0, 517982078305, 581519485585, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 361760323090, 0, 517983196690, 581519517970,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 517981955395,
  0, 0, 696213005635, 0, 0, 0, 0, 371390554420, 0,
  517983049300, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690731845, 0, 581458076485, 654815961925, 728120763205, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696662759815, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 726154892920, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9468016785, 0, 18630613537, 23211909921, 0, 32373949793, 36344969761,
  40926266145, 45507564593, 0, 0, 14049315090, 18162939410, 23211909906, 0, 31763704082,
  36946859538, 40926266130, 45507564594, 0, 0, 0, 18630611235, 23211909651, 0,
  0, 36945618243, 0, 0, 0, 0, 0, 0, 23211872820,
  27793170740, 32373872212, 36341129780, 40925997620, 45507547700, 0, 0, 0, 0,
  0, 27792581445, 32373871429, 36340671301, 40925995845, 45507547973, 0, 0, 0,
  0, 0, 0, 32364442710, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36794746215, 41373877607, 45384680807, 0,
  0, 0, 0, 0, 0, 0, 0, 38960125560, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309100357, 2557875013, 2719582053, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586973816,
  2721339000, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2721338905
]⟩

private def group10_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039266362919, group10_pathWords17, 3, [4, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group10_pathWords17.checked 18039266362919 = true from checked_of_cells (cells := group10_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, some w2691, none, none, none, none, none,
  some w26, some w2, some w13285, none, some w422, some w1044, some w228, some w50, none, none, none, some w25,
  some w3077, none, some w2614, some w1327, some w227, some w56, none, none, none, none, some w27, none,
  some w265, none, none, some w461, none, none, none, none, none, some w31, none, some w13365,
  some w2700, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w10460, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, some w1503, some w4162,
  none, none, none, none, none, some w683, some w15, none, some w10185, some w607, some w124, some w88,
  none, none, none, some w678, some w111, none, some w2443, some w3994, some w123, some w93, none, none,
  none, none, some w563, some w82, some w4788, some w15175, some w4369, some w546, none, none, none, none,
  none, some w675, some w86, some w4354, some w564, some w1274, none, none, none, none, none, none,
  some w725, some w90, none, none, none, none, none, none, none, none, none, some w781,
  some w113, some w10335, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2800, none, none, some w17458, none,
  none, some w24971, none, none, none, none, none, none, some w1685, none, none, some w4762,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w936
]
private def group10_pathWords18 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 517982086465, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361205556130, 0, 517983327250, 581519383090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361090352995, 0, 517981947235,
  581519383075, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517981943380, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 581484319045, 654818550085, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 696696183175, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 32373957953, 36945749313,
  0, 0, 0, 0, 0, 18630611250, 23211909906, 0, 32364582450,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 18630611235, 23211909651, 0,
  31763569187, 36945610083, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32364443220, 36342769940, 40926159380, 45507555860, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36343259461, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43861154183, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413203, 0,
  0, 2022786403, 0, 0, 2719582051, 0, 0, 0, 0,
  0, 0, 2023371284, 0, 0, 2844222228, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2736866663
]⟩

private def group10_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039266365967, group10_pathWords18, 3, [2, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group10_pathWords18.checked 18039266365967 = true from checked_of_cells (cells := group10_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w974, none, some w59, some w1328, some w614, some w11, none, none,
  none, some w2, none, none, none, none, none, some w1103, none, none, none, some w25,
  none, none, none, some w2694, none, some w0, none, none, none, none, some w7, none,
  some w265, none, none, some w461, none, none, none, none, none, some w4, none, some w4644,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w5916, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1739, some w209, some w14, none, some w2539, some w188,
  some w79, some w41, none, none, some w1268, some w683, some w15, none, some w6468, none, none, none,
  none, none, none, some w678, some w111, none, some w7342, none, some w16, some w92, none, none,
  none, none, some w1320, some w22, some w4788, some w5264, none, some w165, none, none, none, none,
  none, some w1479, some w21, none, some w160, some w475, none, none, none, none, none, none,
  some w1502, some w23, none, none, none, none, none, none, none, none, none, some w1467,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w1505, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w11053,
  none, none, some w6395, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, none, none, some w1051,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group10_pathWords19 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361491887665, 0, 517983327265, 581519424145, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 700507972930, 0, 0, 0, 298089816595, 0, 0, 0,
  581519452435, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517981943380, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690797125, 0, 581492609605, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 701778499975, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13494548625, 18630613537, 23211909921, 0, 31763610257, 36946990113,
  40926265905, 45507564577, 0, 0, 13313205570, 18630611250, 23211909906, 0, 32364520770,
  0, 0, 0, 0, 0, 0, 18630611235, 23211909651, 0,
  31763638547, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 32364443220, 36343288100, 0, 45507555620, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 0, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1110866065, 0, 0, 1985227313,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 0, 0, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group10_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039266365975, group10_pathWords19, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group10_pathWords19.checked 18039266365975 = true from checked_of_cells (cells := group10_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w704, none, none, some w1733, some w110, some w13, none, none,
  none, some w2, none, none, none, some w1559, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w1495, none, none, none, none, some w77, none,
  some w265, none, none, some w461, none, none, none, none, none, some w66, none, none,
  none, some w8742, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1406, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2591, none, some w3821, some w14, none, some w3980, some w526,
  some w80, some w449, none, none, some w1898, some w683, some w15, none, some w4151, none, some w85, some w204,
  none, none, none, some w678, some w111, none, none, none, none, none, none, none,
  none, none, some w2593, some w168, some w4788, some w1143, none, some w10310, none, none, none, none,
  none, some w3393, some w169, none, none, some w1203, none, none, none, none, none, none,
  some w3400, some w174, none, none, none, none, none, none, none, none, none, some w2811,
  some w167, some w2349, none, none, none, none, none, none, none, none, some w2761, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w17256,
  some w1786, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w12496, none, none, none, none, some w11208,
  none, none, none, none, none, none, none, none, none, some w4131
]
private def group10_pathWords20 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361691126305, 0, 0, 581519485585, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 581519517970,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 696213005635, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 696213005125, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 726154892920, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9468016785, 0, 18093742625, 23211909921, 0, 31763671697, 36344969761,
  40926266145, 45507564593, 0, 0, 14049315090, 18630611250, 23211909906, 0, 31763704082,
  0, 40926266130, 45507564594, 0, 0, 0, 18630611235, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211872820,
  27793170740, 32364443220, 36945606228, 0, 43513312820, 0, 0, 0, 0,
  0, 27792581445, 32373871429, 0, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32364442710, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36794746215, 41373877607, 45384680807, 0,
  0, 0, 0, 0, 0, 0, 0, 38960125560, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164126865, 1450744353, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742068, 0, 0, 0, 0, 2836543060, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222277
]⟩

private def group10_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039266365991, group10_pathWords20, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group10_pathWords20.checked 18039266365991 = true from checked_of_cells (cells := group10_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w8004, none, none, some w1733, none, some w13, none, none,
  none, none, none, none, none, some w3308, none, some w12, none, none, none, some w25,
  some w744, none, none, none, none, some w1495, none, none, none, none, some w77, none,
  none, none, none, some w5367, none, none, none, none, none, some w66, some w1405, none,
  none, some w32394, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1406, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2439, some w209, some w7312, none, none, none,
  none, some w1275, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1463, some w111, none, none, none, none, some w29048, none, none,
  none, none, some w2593, none, none, none, none, some w1588, none, none, none, none,
  none, none, none, none, none, some w8595, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w12452, some w7771,
  some w1786, none, none, none, none, some w9192, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2800, some w11062, none, none, none,
  none, some w5795, none, none, none, none, some w12496, none, none, none, none, some w24972,
  none, none, none, none, none, none, none, none, none, some w25454
]
private def group10_pathWords21 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 362514326065, 0, 0, 581519485585, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 581519481250,
  0, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 0, 696213005635, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 696616777300, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 0, 0, 696616777285, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 726154892920, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 14067210785, 18630613537, 22657145377, 0, 0, 0,
  0, 45507560225, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 18916942355, 23211909651, 0,
  0, 0, 0, 43513312835, 0, 0, 0, 0, 23211872820,
  0, 0, 0, 0, 43513312852, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 43513312837, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 878082193, 1182308897, 1450744353, 0, 0,
  0, 0, 2844222513, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413203, 1416071443,
  0, 0, 0, 0, 2844222787, 0, 0, 0, 0,
  1450742068, 0, 0, 0, 0, 2719582052, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2836542565
]⟩

private def group10_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17764388463143, group10_pathWords21, 2, [0, 2, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group10_pathWords21.checked 17764388463143 = true from checked_of_cells (cells := group10_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1370, none, some w1125, some w614, some w11, none, none,
  none, some w2, none, none, none, some w745, none, some w1103, none, none, none, some w25,
  none, some w4021, none, some w3716, none, some w0, none, none, none, none, some w7, none,
  none, some w311, none, some w461, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w11704, some w4421, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w9227, none, some w1375,
  some w79, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w23, some w1200, some w1390, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1505, some w37,
  none, none, none, none, none, none, none, none, none, some w11575, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w751, some w193, some w5225, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2658, some w612, some w3265, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w12593, some w427, none, none, none, none, none, none, none, none,
  none, some w25012
]
private def group10_pathWords22 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434902833265, 0, 591147587185, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 700507972930, 0, 0, 0, 298089816595, 0, 434910103315, 0,
  591132976915, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 0, 700643309140, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 580250707030, 654734664790, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 27181881457, 0, 36344965681,
  40926265905, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946650198, 40920884310, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082137, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2271560241, 2557891617, 2737067633, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2266178646, 2586911830, 2836603990, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2435077752,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2722457369
]⟩

private def group10_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039266394647, group10_pathWords22, 2, [0, 5, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group10_pathWords22.checked 18039266394647 = true from checked_of_cells (cells := group10_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w3182, none, some w2697, some w110, some w13, none, none,
  none, some w2, none, some w1982, none, some w1880, none, some w12, none, none, none, some w25,
  none, none, none, some w2512, none, some w1495, none, none, none, none, some w77, none,
  none, some w311, none, some w461, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w31306, some w3567, some w2406,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1406, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7320, none, some w526,
  some w80, some w449, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w174, some w3164, some w3176, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2761, some w161,
  none, none, none, none, none, none, none, none, none, some w29056, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w250, some w2163, some w10057, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6402, some w1670, some w9172, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w10023, some w1595, none, none, none, none, none, none, none, none,
  none, some w25151
]
private def group10_pathWords23 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434918561905, 0, 591131858545, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 434926880530, 0, 591149754130,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  591129961795, 0, 696213005635, 0, 0, 0, 0, 371390554420, 0,
  0, 591147398740, 0, 700643309140, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 580250645590, 654733620310, 728115590230, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 726154892920, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 27182930033, 0, 36344969761,
  40926266145, 45507564593, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36945605718, 40920822870, 45507228758, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 38960125560, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541423897, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2271560481, 2557891633, 2721338993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2266117206, 2585867350, 2836542550, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2436126328,
  2721339000, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234585
]⟩

private def group10_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039266394663, group10_pathWords23, 2, [0, 5, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group10_pathWords23.checked 18039266394663 = true from checked_of_cells (cells := group10_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, some w2402, none, none, none, none,
  some w26, some w2, none, some w19457, none, some w473, some w228, some w50, none, none, none, some w25,
  none, some w2996, none, some w1327, some w227, some w56, none, none, none, none, some w27, none,
  none, some w426, none, some w461, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w15626, some w2461, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w15710, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, some w1902,
  some w4813, none, none, none, some w18047, some w11268, some w15, some w12849, some w2444, some w13007, some w1091, some w88,
  none, none, none, some w678, some w111, none, some w2443, some w881, some w123, some w93, none, none,
  none, none, some w563, some w82, none, some w9298, some w1226, some w9390, none, none, none, none,
  none, some w675, some w86, some w18583, some w3676, some w739, none, none, none, none, none, none,
  some w725, some w90, some w761, some w1434, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w15374, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, some w894, none, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3261, none, some w12659, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2529
]
private def group10_pathWords24 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 591132058945, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434892207010, 0, 591152960530,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 434885007475, 0,
  581519383075, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591129704020, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 580670526550, 654775030870, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 696714084760, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 36947060033,
  41376245057, 0, 0, 0, 14870124962, 18630289682, 23211909906, 27180762930, 31763569202,
  36796983090, 41397146642, 45507564562, 0, 0, 0, 18630611235, 23211909651, 0,
  31763569187, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 36794758740, 41373890132, 45384693332, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36291907909, 40923439429, 45507354949, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43544630297, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 2271559986, 0, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268206166, 0, 2736887926, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2719241848
]⟩

private def group10_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039266492943, group10_pathWords24, 3, [1, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group10_pathWords24.checked 18039266492943 = true from checked_of_cells (cells := group10_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1981, none, some w107, some w614, some w11, none, none,
  none, some w2, none, none, none, none, none, some w1103, none, none, none, some w25,
  none, none, none, some w2694, none, some w0, none, none, none, none, some w7, none,
  none, some w426, none, some w461, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w19632, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w17970, some w1739, some w209, some w14, some w26692, some w2539, some w1375,
  some w418, some w41, none, none, some w1268, some w11268, some w15, none, none, some w18659, none, some w19206,
  none, none, none, some w678, some w111, some w18270, some w7342, some w27882, some w16, some w92, none, none,
  none, none, some w18199, some w22, none, some w9298, some w1226, some w9390, none, none, none, none,
  none, some w18316, some w21, some w18585, none, some w189, none, none, none, none, none, none,
  some w18406, some w23, some w181, some w523, none, none, none, none, none, none, none, some w1467,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w1505, some w37,
  none, none, none, none, none, none, none, none, none, some w19119, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w751, some w193, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w12593, some w427, none, none, none, none, none, none, none, none,
  none, some w4757
]
private def group10_pathWords25 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434910103345, 0, 591152960545, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 700507972930, 0, 0, 0, 298089816595, 0, 0, 0,
  581519452435, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591129704020, 0, 700643309140, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 580803175510, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754327697, 13494548625, 18630613537, 23211909921, 27181414545, 31763610257, 36344965681,
  41397146657, 45507564577, 0, 0, 13313205570, 18630289682, 23211909906, 0, 0,
  36796065090, 0, 45385999682, 0, 0, 0, 18630611235, 23211909651, 27181291635,
  31763638547, 36794816115, 40926265875, 45507564579, 0, 0, 0, 0, 23206727972,
  27793174820, 0, 36794758740, 41373890132, 45384693332, 0, 0, 0, 0,
  0, 27710263877, 32373936709, 36300198469, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 31047361622, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879055897, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560241, 2557891617, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2435077752,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2722457481
]⟩

private def group10_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039266492951, group10_pathWords25, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 43
  validPaths := (show group10_pathWords25.checked 18039266492951 = true from checked_of_cells (cells := group10_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w84, none, some w1733, some w110, some w13, none, none,
  none, some w2, none, some w83, none, some w1559, none, some w12, none, none, none, some w25,
  none, some w322, none, none, none, some w1495, none, none, none, none, some w77, none,
  none, none, none, some w461, none, none, none, none, none, some w66, none, some w967,
  none, none, none, none, none, none, none, none, some w74, none, none, some w3885,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1406, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2591, none, some w209, some w202, some w2251, some w3980, some w526,
  some w80, some w449, none, none, some w1898, some w683, some w203, some w4774, some w4151, none, some w85, some w204,
  none, none, none, some w678, some w1120, some w4335, none, none, none, none, none, none,
  none, none, some w2593, some w168, none, none, none, some w1588, none, none, none, none,
  none, some w3393, some w169, some w27875, some w2299, some w5289, none, none, none, none, none, none,
  some w3400, some w174, none, some w6954, none, none, none, none, none, none, none, some w2811,
  some w167, some w2349, none, none, none, none, none, none, none, none, some w2761, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, some w6409, some w1944, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4318, some w25455, none, none, none, none, none, none, none, none,
  none, some w9154
]
private def group10_pathWords26 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434991899425, 0, 581519485585, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 581519517970,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 0, 696213005635, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690731845, 0, 591129692005, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 700643308630, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 726154892920, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9468016785, 0, 18630613537, 22675039009, 27186993697, 31763671697, 36344969761,
  40926266145, 45507564593, 0, 0, 14049315090, 18630611250, 22675038994, 27186991410, 31763704082,
  0, 40926266130, 45507564594, 0, 0, 0, 18630611235, 22675038739, 27186991395,
  0, 0, 0, 0, 0, 0, 0, 0, 23211872820,
  27793170740, 0, 0, 0, 43513312852, 0, 0, 0, 0,
  0, 27792581445, 32373871429, 36794746725, 41373878117, 43790206789, 0, 0, 0,
  0, 0, 0, 32364442710, 36945605718, 0, 43513312342, 0, 0,
  0, 0, 0, 0, 0, 36794746215, 41373877607, 45384680807, 0,
  0, 0, 0, 0, 0, 0, 0, 38960125560, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 2557753889, 2844214049, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585867384,
  2836542584, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719172489
]⟩

private def group10_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039266624039, group10_pathWords26, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group10_pathWords26.checked 18039266624039 = true from checked_of_cells (cells := group10_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, none, none, some w1733, some w110, some w13, none, none,
  none, some w2, none, none, none, some w1559, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w1495, none, none, none, none, some w77, some w1162,
  none, none, none, some w461, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1245, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1406, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w1899, some w274, some w14, some w302, some w3980, some w526,
  some w80, some w973, none, none, some w1898, some w273, some w15, some w303, some w4151, some w27702, some w85, some w993,
  none, none, none, some w1052, some w111, some w1121, none, none, none, some w29046, none, none,
  none, none, some w1599, some w168, none, none, none, some w1588, none, none, none, none,
  none, some w3393, some w169, none, none, some w1203, none, none, none, none, none, none,
  some w3400, some w174, some w2762, some w6958, none, none, none, none, none, none, none, some w1521,
  some w167, some w2349, none, none, none, none, none, none, none, none, some w1622, some w29678,
  none, none, none, none, none, none, none, none, none, some w1822, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, some w2738, some w11238, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24510, some w10056, none, none, none, none, none, none, none, none,
  none, some w17743
]
private def group10_pathWords27 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 0, 0, 581519485585, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 581519517970,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 696213005635, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 726154892920, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 14050433569, 18648507169, 23211909921, 27238441761, 31763671697, 36344969761,
  40926266145, 45507494689, 0, 0, 14049315090, 18648507154, 23211909906, 27238441746, 31763704082,
  36327106834, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  0, 0, 0, 43513312579, 0, 0, 0, 0, 23498203444,
  27793170740, 0, 0, 0, 43513312852, 0, 0, 0, 0,
  0, 27792581445, 32373871429, 0, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32364442710, 36945605718, 41373877622, 43790206806, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 45384680807, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 45384680824,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 2557821729, 2844218417, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2435007864,
  2719171960, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2721339273
]⟩

private def group10_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039266886183, group10_pathWords27, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group10_pathWords27.checked 18039266886183 = true from checked_of_cells (cells := group10_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, some w3722, none, none, none,
  some w26, some w2, none, none, some w13339, some w1044, some w354, some w50, none, none, none, some w25,
  none, none, some w4197, some w1327, some w3319, some w56, none, none, none, none, some w27, none,
  none, none, some w215, some w3203, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w3437, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w11754, none, none, none, none, none, none,
  none, none, none, none, none, some w4982, some w130, some w1318, some w14, none, none, none,
  some w2344, some w5575, none, none, none, some w683, some w15, some w14999, some w11358, some w913, some w124, some w771,
  none, none, none, some w678, some w111, some w4773, some w2443, some w881, some w123, some w93, none, none,
  none, none, some w4140, some w82, none, none, some w5277, some w1130, none, none, none, none,
  none, some w4775, some w86, none, some w1160, some w6525, none, none, none, none, none, none,
  some w4582, some w90, some w4365, some w679, none, none, none, none, none, none, none, some w4790,
  some w657, some w1357, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w13193, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14578, none,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4548
]
private def group10_pathWords28 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 662021039425,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 508217099170, 581519383090,
  662372242450, 728121033010, 0, 0, 0, 298089816595, 0, 0, 508216650115,
  581519383075, 661983160195, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 661982312020, 726155163220, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 653810287975, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696731980825,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11333494081, 15729124673, 18630588961, 23211909921, 0, 0, 0,
  41398265153, 43545748801, 0, 0, 0, 18630611250, 23211909906, 27180762018, 31763568690,
  36344959906, 40926265650, 43896951826, 0, 0, 0, 18630611235, 23211909651, 27180312963,
  31763569187, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211516436,
  27793175060, 0, 0, 38960395860, 43507021396, 0, 0, 0, 0,
  0, 27786879301, 32373940549, 0, 41373894501, 45384697701, 0, 0, 0,
  0, 0, 0, 32273208406, 36946711638, 40863142998, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 35334997351, 40854701415, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951833, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1985223043, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2585871719
]⟩

private def group10_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039274750479, group10_pathWords28, 3, [2, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group10_pathWords28.checked 18039274750479 = true from checked_of_cells (cells := group10_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w19412, none, some w132, some w1733, some w110, some w13, none, none,
  none, some w2, some w10386, none, some w131, some w1559, none, some w12, none, none, none, some w25,
  none, none, some w921, none, none, some w1495, none, none, none, none, some w77, none,
  none, none, none, some w461, none, none, none, none, none, some w66, none, none,
  some w1910, some w15734, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w3445, none, none,
  none, none, none, none, none, none, some w94, some w1406, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2591, none, some w209, some w14, some w245, some w3061, some w526,
  some w80, some w449, none, none, some w1898, some w683, some w15, some w258, some w4151, none, some w85, some w204,
  none, none, none, some w678, some w111, some w1373, some w5540, none, none, none, none, none,
  none, none, some w2593, some w168, none, none, none, some w1588, none, none, none, none,
  none, some w3393, some w169, none, some w28237, some w2451, none, none, none, none, none, none,
  some w3400, some w174, some w3678, some w5581, none, none, none, none, none, none, none, some w2811,
  some w167, some w2349, none, none, none, none, none, none, none, none, some w2761, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w24517, some w17783, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group10_pathWords29 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371384855185, 0, 508224447265, 581519485585, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 371384887570, 0, 508224447250, 581519517970,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 508224446995,
  0, 0, 696213005635, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 661982054245, 726154905445, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 700643296615, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 726154892920, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9468016785, 0, 18630613537, 23211909921, 27188110113, 31764027937, 36344969761,
  40926266145, 45507564593, 0, 0, 14049315090, 18630611250, 23211909906, 27188110098, 31763704082,
  0, 40926266130, 45507564594, 0, 0, 0, 18630611235, 23211909651, 27188109843,
  31764025635, 0, 0, 0, 0, 0, 0, 0, 23211872820,
  27793170740, 0, 0, 0, 43513312852, 0, 0, 0, 0,
  0, 27792581445, 32373871429, 0, 38960138085, 43506763621, 0, 0, 0,
  0, 0, 0, 32364442710, 36945605718, 41373878390, 43790206038, 0, 0,
  0, 0, 0, 0, 0, 36794746215, 41373877607, 45384680807, 0,
  0, 0, 0, 0, 0, 0, 0, 38960125560, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2436138853, 2736887877, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group10_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039283139111, group10_pathWords29, 3, [4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group10_pathWords29.checked 18039283139111 = true from checked_of_cells (cells := group10_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w11675, none, some w1044, some w228, some w50, none, none, none, some w25,
  none, some w11674, none, some w1327, some w227, some w56, none, none, none, none, some w27, none,
  some w699, none, none, some w461, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, some w275, none,
  none, none, none, none, none, some w683, some w15, some w8494, some w289, some w913, some w124, some w88,
  none, none, none, some w678, some w111, some w7871, some w1158, some w881, some w123, some w93, none, none,
  none, none, some w563, some w986, some w3662, none, none, some w1588, none, none, none, none,
  none, some w675, some w86, none, none, some w1203, none, none, none, none, none, none,
  some w725, some w90, some w4811, some w2081, none, none, none, none, none, none, none, some w781,
  some w113, some w10325, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4748, none, none, none, none,
  none, some w5511, none, none, none, none, none, none, none, none, none, some w25107
]
private def group10_pathWords30 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444617300530, 0, 581519383090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 444617300515, 0,
  581519383075, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 31768290081, 0,
  0, 0, 0, 0, 0, 18630611250, 23211909906, 27788579746, 31768290066,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 18630611235, 23211909651, 27788579491,
  31768289811, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27256304148, 31768289812, 0, 0, 43513312852, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 0, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 41373948022, 43789867126, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43790206311, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1166647827, 0,
  0, 0, 0, 0, 2844082467, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2736887892
]⟩

private def group10_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039299916303, group10_pathWords30, 3, [2, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group10_pathWords30.checked 18039299916303 = true from checked_of_cells (cells := group10_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w30716, none, some w1733, some w110, some w13, none, none,
  none, some w2, none, some w30717, none, some w1559, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w1495, none, none, none, none, some w77, none,
  some w633, none, none, some w461, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w812, some w32755,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1406, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2591, none, some w209, some w14, some w3830, some w275, some w526,
  some w80, some w449, none, none, some w1898, some w683, some w15, none, some w289, none, some w85, some w204,
  none, none, none, some w678, some w111, none, some w1158, none, none, none, none, none,
  none, none, some w2593, some w1571, some w27216, none, none, some w1588, none, none, none, none,
  none, some w3393, some w169, none, none, some w1203, none, none, none, none, none, none,
  some w3400, some w174, some w28236, some w1793, none, none, none, none, none, none, none, some w2811,
  some w167, some w2349, none, none, none, none, none, none, none, none, some w2761, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, some w5219, some w1538, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w7806, some w25453, none, none, none, none, none, none, none, none,
  none, some w4124
]
private def group10_pathWords31 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444617403025, 0, 581519485585, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 444617435410, 0, 581519517970,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 696213005635, 0, 0, 0, 0, 371390554420, 0,
  508292636980, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 726154893430, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 726154892920, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9468016785, 0, 18630613537, 23211909921, 27788589601, 31768290081, 36344969761,
  40926266145, 45507564593, 0, 0, 14049315090, 18630611250, 23211909906, 0, 31768290066,
  0, 40926266130, 45507564594, 0, 0, 0, 18630611235, 23211909651, 0,
  31768289811, 0, 0, 0, 0, 0, 0, 0, 23211872820,
  27256299828, 31768252980, 0, 0, 43513312852, 0, 0, 0, 0,
  0, 27792581445, 32373871429, 0, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32364442710, 36945605718, 38960126070, 43506751606, 0, 0,
  0, 0, 0, 0, 0, 36794746215, 41373877607, 45384680807, 0,
  0, 0, 0, 0, 0, 0, 0, 38960125560, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 2555656737, 2844082977, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585867352,
  2836542552, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719171977
]⟩

private def group10_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039299916327, group10_pathWords31, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group10_pathWords31.checked 18039299916327 = true from checked_of_cells (cells := group10_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, none, none, some w31049, some w1733, none, some w13, none, none,
  none, none, none, none, some w31048, some w3308, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w1495, none, none, none, none, some w77, none,
  none, none, none, some w5367, none, none, none, none, none, some w66, some w1557, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1716, some w32754, none, none,
  none, none, none, none, none, none, some w94, some w1406, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1844, none, none, none, none, some w3980, some w27621,
  none, some w1334, none, none, none, none, none, none, some w5539, some w27620, none, some w1358,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2811,
  none, some w2349, none, none, none, none, none, none, none, none, none, some w29677,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23316, none, none,
  none, none, some w1499, some w250, none, some w17950, none, none, none, none, none, none,
  some w6054, some w1021, none, some w12735, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w11126, none, some w2588, none, none, none, none, none, none,
  none, none, none, some w17733
]
private def group10_pathWords32 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 0, 517094976145, 581519485585, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 517094971810, 581519481250,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 696213005635, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 696616777300, 0, 0, 0, 0, 0,
  444690731845, 509115241285, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982041735, 726154892935, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 726154892920, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434087473, 0, 0, 0, 0, 31763671697, 36058638993,
  0, 45506446113, 0, 0, 0, 0, 0, 0, 31763667362,
  36058634658, 0, 45506446098, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36794746215, 0, 45384680807, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45384680808,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 591751313, 0, 0, 0, 0, 2019902241,
  2271560481, 0, 2844152881, 0, 0, 0, 0, 0, 0,
  2019902226, 2271560466, 0, 2844152882, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2299741543, 0, 2719171943,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2719171944
]⟩

private def group10_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17764455563815, group10_pathWords32, 2, [0, 1, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group10_pathWords32.checked 17764455563815 = true from checked_of_cells (cells := group10_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, none, some w1592, some w614, some w117, none, none,
  some w26, some w2, some w285, none, none, some w2999, some w228, some w579, none, none, none, some w25,
  some w8010, none, none, some w2837, some w227, some w0, none, none, none, none, some w27, none,
  none, none, none, some w419, none, none, none, none, none, some w31, none, none,
  none, some w32408, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1249, some w3979, some w1375,
  some w79, some w41, none, none, some w613, some w121, some w15, some w1035, some w7340, some w913, some w124, some w88,
  none, none, none, some w158, some w111, some w10158, some w6118, some w2170, some w16, some w93, none, none,
  none, none, some w656, some w82, none, none, none, some w1036, none, none, none, none,
  none, some w773, some w86, none, none, some w1110, none, none, none, none, none, none,
  some w832, some w90, none, some w29089, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w894, none, some w1760, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2529
]
private def group10_pathWords33 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 0, 581519452465, 654820256305,
  702637560865, 0, 0, 251665994770, 298089816850, 371390558530, 0, 0, 581519358370,
  654820250530, 702637560850, 0, 0, 0, 298089816595, 371390555155, 0, 0,
  581519354515, 654820250275, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 696878991205, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27793175105, 31763638577, 36344965681,
  40926265905, 45507564577, 0, 0, 15442793490, 18630611730, 23211909906, 27793174850, 31763544482,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27793171475,
  31763540627, 36344965779, 40926265875, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 0, 0, 43546867284, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 0, 43554936950, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2271559986, 0, 2844222786, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2719241848
]⟩

private def group10_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040071668255, group10_pathWords33, 3, [1, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group10_pathWords33.checked 18040071668255 = true from checked_of_cells (cells := group10_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w3865, none, none, some w807, some w110, some w13, none, none,
  some w26, some w2, some w824, none, none, some w2999, some w228, some w12, none, none, none, some w25,
  some w3557, none, none, some w2837, some w227, some w56, none, none, none, none, some w27, none,
  none, none, none, some w419, none, none, none, none, none, some w31, none, none,
  none, some w32369, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, none, none, none, none, some w526,
  some w80, some w449, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w881, some w123, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17225, none,
  none, none, none, some w250, some w2163, some w2664, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1295,
  some w611, some w5795, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w7800, some w2529, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group10_pathWords34 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390554945, 0, 0, 581519514145, 654820260385,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 0, 0, 581519358370,
  654820250530, 728121033490, 0, 0, 0, 298089816595, 371390554435, 0, 0,
  581519354515, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 696124016485, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 0, 0, 0, 0, 36344969761,
  40926266145, 45507564593, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 965174593, 0, 0, 0, 0,
  2271560481, 2557891633, 2844222785, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271559971, 2557891603, 2844222787, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2467583608,
  2719241848, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group10_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040071668271, group10_pathWords34, 2, [0, 2, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group10_pathWords34.checked 18040071668271 = true from checked_of_cells (cells := group10_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w3075, some w166, some w3, none, none, none, none, none, some w2469, none, none,
  some w26, some w2, none, none, none, some w2999, some w228, some w579, none, none, none, some w25,
  none, none, none, some w2837, some w227, some w56, none, none, none, none, some w27, some w344,
  none, none, none, some w32406, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w613, none, none, none, none, some w913, some w124, some w88,
  none, none, none, none, none, none, none, some w18616, some w123, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w711, some w6181,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14463, none, none, none,
  none, some w894, some w398, some w1641, none, none, none, none, none, none, none, some w1295,
  some w611, some w2166, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17608, some w3962, none, none, none, none, none, none, none, none,
  none, some w7812
]
private def group10_pathWords35 : PathTable 10 := ⟨#[
  0, 181353801025, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  696749876545, 0, 0, 251665994770, 298089816850, 0, 0, 0, 581519358370,
  654820250530, 702637560850, 0, 0, 0, 298089816595, 0, 0, 0,
  581519354515, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 0, 0, 696749876500, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15442793490, 0, 0, 0, 0,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 36344769171, 40926265635, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 45418108536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 965174546, 0, 0, 0,
  0, 2271559986, 2557891602, 2844222738, 0, 0, 0, 0, 0,
  0, 0, 2271559971, 2557891603, 2844222739, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2468435576,
  2736871032, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719311753
]⟩

private def group10_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040071668303, group10_pathWords35, 2, [1, 2, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group10_pathWords35.checked 18040071668303 = true from checked_of_cells (cells := group10_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, none, some w1592, some w614, some w117, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w25,
  none, some w3078, none, none, none, some w0, none, none, none, none, some w7, some w344,
  none, some w31411, some w3197, some w5917, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w32409,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, none, none, none, some w1375,
  some w79, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w11410, some w1225, some w1131, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w711, some w6181,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2525,
  none, none, none, some w751, some w193, some w12681, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w5215, some w2431, some w1943,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17608, some w3962, none, none, none, none, none, none, none, none,
  none, some w7812
]
private def group10_pathWords36 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 0, 581519452465, 654820256305,
  702637560865, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 444690744595, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  0, 581516368420, 654820063780, 702637560100, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 696943614070, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 0, 0, 0, 36344965681,
  40926265905, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 36344773156, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 45418108536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413233, 0, 0, 0,
  2271560241, 2557891617, 2744677969, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271548196, 2557890852, 2744677972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2468435576,
  2736871032, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719311753
]⟩

private def group10_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040071668311, group10_pathWords36, 2, [0, 3, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group10_pathWords36.checked 18040071668311 = true from checked_of_cells (cells := group10_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w2906, none, some w807, some w110, some w13, none, none,
  none, some w2, none, some w1491, none, none, none, some w12, none, none, none, some w25,
  none, some w2005, none, none, none, none, none, none, none, none, some w77, some w344,
  none, some w31410, some w2917, some w1781, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, some w32376,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w25885, some w4764, some w116, some w14, some w6459, some w1901, some w526,
  some w80, some w449, none, none, some w436, some w121, some w15, some w18351, some w4351, some w27765, some w85, some w6523,
  none, none, none, some w158, some w111, none, some w5820, some w18616, some w7945, some w1251, none, none,
  none, none, some w264, some w168, some w27186, some w9288, some w3545, some w3550, none, none, none, none,
  none, some w400, some w169, none, none, some w1110, none, none, none, none, none, none,
  some w479, some w174, none, none, none, none, none, none, none, none, none, some w662,
  some w167, some w29024, none, none, none, none, none, none, none, none, some w711, some w6181,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2525,
  none, none, none, none, some w2163, some w12681, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w5220, some w1943,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w7812
]
private def group10_pathWords37 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690740305, 0, 581519514145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 444690810130, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 444690732355, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690800980,
  0, 581516306740, 654820059700, 728121020980, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 696141453430, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11334612561, 13599536721, 18630611745, 23211909921, 27793175633, 31763700257, 36344969761,
  40926266145, 45507564593, 0, 0, 15729124626, 18630611730, 23211909906, 27792721170, 32373949714,
  36344773026, 40926266130, 43914847506, 0, 0, 0, 18630613539, 23211909651, 0,
  32373871939, 36344769171, 40926253731, 45507563811, 0, 0, 0, 0, 23211909684,
  27793170740, 31760492852, 36344769076, 40926253620, 45507563828, 0, 0, 0, 0,
  0, 27793175061, 32373871429, 0, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32373940566, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41373877607, 43508840839, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 45418108536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413233, 0, 0, 0,
  0, 2557891633, 2744677969, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557890868, 2744677972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719311753
]⟩

private def group10_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040071668327, group10_pathWords37, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group10_pathWords37.checked 18040071668327 = true from checked_of_cells (cells := group10_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w3075, some w166, some w3, none, some w529, none, none, none, some w2469, none, none,
  some w26, some w2, none, some w600, none, some w2999, some w228, some w579, none, none, none, some w25,
  none, some w8021, none, some w2837, some w227, some w56, none, none, none, none, some w27, some w109,
  none, some w31415, some w8721, some w3888, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w32415,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w613, none, none, none, none, some w913, some w124, some w88,
  none, none, none, none, none, none, none, some w881, some w123, some w176, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4114, none, none, none,
  none, some w894, some w398, some w7820, none, none, none, none, none, none, none, some w17568,
  some w6410, some w4558, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6066, some w1581, none, none, none, none, none, none, none, none,
  none, some w2284
]
private def group10_pathWords38 : PathTable 10 := ⟨#[
  0, 181353801025, 217592587585, 298089816865, 0, 444690801985, 0, 0, 0,
  696749876545, 0, 0, 251665994770, 298089816850, 0, 444690797650, 0, 581519358370,
  654820250530, 702637560850, 0, 0, 0, 298089816595, 0, 444690748435, 0,
  581519354515, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  0, 581517873940, 654820156180, 702637560340, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 697195272310, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15442793490, 0, 0, 0, 0,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 36344959651, 40926265635, 45507564051, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070290, 0, 0, 0,
  0, 2271559986, 2557891602, 2744677970, 0, 0, 0, 0, 0,
  0, 0, 2309116947, 2557891091, 2844222755, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2467452536,
  2735887992, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737137545
]⟩

private def group10_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040071668367, group10_pathWords38, 2, [1, 2, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group10_pathWords38.checked 18040071668367 = true from checked_of_cells (cells := group10_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w1592, some w614, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, none, none, some w419, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, some w3979, some w11411,
  some w79, some w41, none, none, some w17, some w121, some w15, none, none, none, none, some w456,
  none, none, none, some w158, some w111, none, none, some w2170, some w16, some w176, none, none,
  none, none, some w156, some w22, some w352, none, none, some w2218, none, none, none, none,
  none, some w146, some w21, none, none, some w1110, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, some w187, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, some w12453, some w2525,
  none, none, none, none, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14479, none, none, none, none,
  none, some w4558, none, none, none, none, none, none, none, none, none, some w1198
]
private def group10_pathWords39 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 581519452465, 654820256305,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 31763638577, 36344867121,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  0, 0, 43914847554, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 36344965779, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 32373936724, 0, 0, 43914847524, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 965174561, 1164413233, 0, 0, 0,
  0, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1112963219, 0,
  0, 0, 0, 0, 2844222755, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844222756
]⟩

private def group10_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040071668375, group10_pathWords39, 3, [0, 2, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group10_pathWords39.checked 18040071668375 = true from checked_of_cells (cells := group10_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w989, none, some w807, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w109,
  none, none, none, some w1113, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w116, some w14, some w15038, some w1644, some w526,
  some w80, some w5863, none, none, some w183, some w121, some w15, some w1763, none, some w1573, some w85, some w204,
  none, none, none, some w158, some w111, some w3273, none, none, none, some w176, none, none,
  none, none, some w264, some w168, some w352, some w27771, some w1554, some w2175, none, none, none, none,
  none, some w146, some w169, none, none, some w1110, none, none, none, none, none, none,
  some w159, some w174, none, some w29094, none, none, none, none, none, none, none, some w200,
  some w167, none, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, some w5762, none, some w2525,
  none, none, none, none, none, some w1119, none, none, none, some w2959, none, none,
  none, none, none, some w7820, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1943
]
private def group10_pathWords40 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690810145, 0, 581519514145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690797140,
  0, 0, 0, 728121024820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611745, 23211909921, 27792721185, 32373949729, 36344969761,
  40926266145, 43914847521, 0, 0, 14049315234, 18630611730, 23211909906, 27793175634, 0,
  36344969634, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27793171779,
  0, 0, 0, 45507564051, 0, 0, 0, 0, 23211909684,
  27793170740, 32373936724, 36344867124, 40926257460, 45507564084, 0, 0, 0, 0,
  0, 27793174821, 32373871429, 0, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32373936726, 36945605718, 0, 43574859894, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 627542321, 0, 1164413233, 0, 0, 0,
  0, 0, 2844222753, 0, 0, 0, 1164413234, 0, 0,
  0, 0, 0, 2744677970, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2744677972
]⟩

private def group10_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040071668391, group10_pathWords40, 3, [0, 1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group10_pathWords40.checked 18040071668391 = true from checked_of_cells (cells := group10_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w3075, some w166, some w3, none, some w4636, none, none, none, some w2469, none, none,
  some w26, some w2, none, some w477, none, some w2999, some w228, some w579, none, none, none, some w25,
  none, some w4635, none, some w2837, some w227, some w56, none, none, none, none, some w27, some w490,
  none, some w31416, some w4424, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w32371,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w116, some w14, some w2252, some w5549, some w7909,
  some w2504, some w141, none, none, some w613, some w121, some w15, some w3831, some w851, some w913, some w124, some w142,
  none, none, none, some w158, some w111, none, some w5260, some w881, some w123, some w93, none, none,
  none, none, some w656, some w82, some w27196, some w5265, some w684, some w1276, none, none, none, none,
  none, some w752, some w86, none, none, some w1110, none, none, none, none, none, none,
  some w862, some w90, none, none, none, none, none, none, none, none, none, some w1053,
  some w113, some w795, none, none, none, none, none, none, none, none, some w1129, some w114,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w3514, some w1615, some w2207, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6861, some w6864, none, none, none, none, none, none, none, none,
  none, some w7283
]
private def group10_pathWords41 : PathTable 10 := ⟨#[
  0, 181353801025, 217592587585, 298089816865, 0, 444690740545, 0, 0, 0,
  696749876545, 0, 0, 251665994770, 298089816850, 0, 444690813970, 0, 581519358370,
  654820250530, 702637560850, 0, 0, 0, 298089816595, 0, 444690732115, 0,
  581519354515, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444690731860,
  0, 581518860820, 654820221460, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 696125724790, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630611745, 23211909921, 27793175873, 32373880129, 36344928801,
  40926263841, 45507564321, 0, 0, 15442793490, 18630611730, 23211909906, 27792725010, 32373953554,
  36344959906, 40926265650, 45507564306, 0, 0, 0, 18630613539, 23211909651, 0,
  32373871699, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 31763046932, 36344930836, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27793170741, 32373940549, 0, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32373871446, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2309182482, 2557891346, 2844222770, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586007160,
  2719176312, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2721408905
]⟩

private def group10_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040071668495, group10_pathWords41, 3, [1, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 40
  validPaths := (show group10_pathWords41.checked 18040071668495 = true from checked_of_cells (cells := group10_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w1592, some w614, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w490,
  none, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w150, some w116, some w14, some w1464, some w281, some w7909,
  some w2504, some w141, none, none, some w17, some w121, some w15, some w373, none, none, none, some w142,
  none, none, none, some w158, some w111, some w2597, none, some w2170, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1322, some w8533, some w162, some w365, none, none, none, none,
  none, some w752, some w21, none, none, some w1110, none, none, none, none, none, none,
  some w862, some w23, none, some w11559, none, none, none, none, none, none, none, some w1053,
  some w35, some w187, none, none, none, none, none, none, none, none, some w1129, some w37,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2067, some w772, some w2437, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6861, some w6864, none, none, none, none, none, none, none, none,
  none, some w7283
]
private def group10_pathWords42 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 581519452465, 654820256305,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690731860,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 15442793505, 18630611745, 23211909921, 27792725025, 32373953569, 36344928801,
  40926263841, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 0,
  0, 0, 45507564306, 0, 0, 0, 18630613539, 23211909651, 27793171539,
  0, 36344965779, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32373871444, 36344928804, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793170741, 32373936709, 0, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32373871446, 36946650198, 0, 43559131254, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2309182497, 2557891361, 2844222769, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586007160,
  2719176312, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2721408905
]⟩

private def group10_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040071668503, group10_pathWords42, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group10_pathWords42.checked 18040071668503 = true from checked_of_cells (cells := group10_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w3075, some w166, some w3, none, none, none, none, none, some w2469, none, none,
  some w26, some w2, some w730, none, none, some w2999, some w228, some w579, none, none, none, some w25,
  some w1589, none, none, some w2837, some w227, some w56, none, none, none, none, some w27, none,
  some w401, none, none, some w419, none, none, none, none, none, some w31, none, none,
  none, some w32405, none, none, none, none, none, none, some w34, none, none, none,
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
  none, none, none, none, none, none, none, none, some w2202, none, none, none,
  none, some w894, some w398, some w7287, none, none, none, none, none, none, none, some w1295,
  some w611, some w5513, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4755, some w7294, none, none, none, none, none, none, none, none,
  none, some w2486
]
private def group10_pathWords43 : PathTable 10 := ⟨#[
  0, 181353801025, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  696749876545, 0, 0, 251665994770, 298089816850, 361154255410, 0, 0, 581519358370,
  654820250530, 702637560850, 0, 0, 0, 298089816595, 361154255395, 0, 0,
  581519354515, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 696749875525, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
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
  0, 0, 0, 0, 0, 983070226, 0, 0, 0,
  0, 2271559986, 2557891602, 2744677906, 0, 0, 0, 0, 0,
  0, 0, 2271559971, 2557891603, 2844221731, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586973816,
  2838632056, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736875401
]⟩

private def group10_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040071669263, group10_pathWords43, 2, [1, 2, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group10_pathWords43.checked 18040071669263 = true from checked_of_cells (cells := group10_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w30310, none, some w1558, some w1592, some w614, some w117, none, none,
  none, some w2, none, none, some w1117, none, none, none, none, none, none, some w25,
  some w8664, none, some w8038, none, none, some w0, none, none, none, none, some w7, none,
  some w401, none, none, some w419, none, none, none, none, none, some w4, none, some w31363,
  some w8720, some w10468, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w32411, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14, none, none, some w1375,
  some w79, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w18606, some w1709, some w1676, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1106, none, none, some w751, some w193, some w17887, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, some w4317, some w10058, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4755, some w7294, none, none, none, none, none, none, none, none,
  none, some w25011
]
private def group10_pathWords44 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361485666145, 0, 517983061345, 581519452465, 654820256305,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  0, 0, 0, 0, 0, 298089816595, 361491887635, 0, 517982148115,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690797125, 0, 581451752005, 654816027205, 702637544005, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 696948701575, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 23211909921, 0, 0, 36344965681,
  40926265905, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 36340736581, 40925999685, 45507547717, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450742561, 0, 0,
  2271560241, 2557891617, 2838644065, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 2557874757, 2721679205, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586973816,
  2838632056, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2722455865
]⟩

private def group10_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040071669271, group10_pathWords44, 2, [0, 4, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group10_pathWords44.checked 18040071669271 = true from checked_of_cells (cells := group10_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w4394, none, some w4199, some w807, some w110, some w13, none, none,
  none, some w2, some w4396, none, some w3562, none, none, some w12, none, none, none, some w25,
  none, none, some w3872, none, none, none, none, none, none, none, some w77, none,
  some w401, none, none, some w419, none, none, none, none, none, some w66, none, some w31360,
  some w4652, some w3332, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w32379, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w14, none, some w1901, some w526,
  some w80, some w449, none, none, some w183, some w121, some w15, none, some w27348, some w6484, some w85, some w204,
  none, none, none, some w158, some w111, none, none, some w7374, none, none, none, none,
  none, none, some w264, some w168, some w6124, some w27719, some w7942, some w5599, none, none, none, none,
  none, some w308, some w169, some w10208, some w4806, some w5052, none, none, none, none, none, none,
  some w336, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23510, some w1840, none,
  none, none, none, some w25517, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w23698, none, none, none, none, some w11239,
  none, none, none, none, none, none, none, none, none, some w10058
]
private def group10_pathWords45 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361627223905, 0, 517982078305, 581519514145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 361760323090, 0, 517983196690, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 517981955395,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517983049300, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 581450765125, 654815961925, 728120763205, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696159320455, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 23211909921, 0, 31763700257, 36344969761,
  40926266145, 45507564593, 0, 0, 14049315234, 18630611730, 23211909906, 0, 32366679570,
  36946859538, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 36945618243, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32366532180, 36340672820, 40925997620, 45507547700, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36340671301, 40925995845, 45507547973, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1134065170, 1450742546, 0,
  0, 0, 0, 2838779410, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1444063540, 0, 0, 0, 0, 2844221748, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2721679205
]⟩

private def group10_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040071669287, group10_pathWords45, 3, [1, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group10_pathWords45.checked 18040071669287 = true from checked_of_cells (cells := group10_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w3075, some w166, some w3, none, none, some w634, none, none, some w2469, none, none,
  some w26, some w2, some w698, none, some w793, some w2999, some w228, some w579, none, none, none, some w25,
  some w609, none, some w10418, some w2837, some w227, some w56, none, none, none, none, some w27, none,
  some w72, none, none, some w419, none, none, none, none, none, some w31, none, some w31384,
  some w19762, some w4210, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w32417, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w111, none, none, some w13033, some w123, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w15173, some w1288, some w1359, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2736, none, none, some w1295,
  some w24776, some w2115, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1686, some w4545, some w10058, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1966, some w2739, none, none, none, none, none, none, none, none,
  none, some w25022
]
private def group10_pathWords46 : PathTable 10 := ⟨#[
  0, 181353801025, 217592587585, 298089816865, 0, 0, 517983069505, 0, 0,
  696749876545, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 581519358370,
  654820250530, 702637560850, 0, 0, 0, 298089816595, 361086028195, 0, 517982278675,
  581519354515, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690800965, 0, 581475840325, 654817505605, 702637547845, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 697483475335, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 23211909651, 0,
  0, 36945941523, 40926265635, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 36342214981, 40926064965, 45507551557, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1450744355,
  0, 0, 2271559971, 2586203155, 2844221971, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309169477, 2557878597, 2721679205, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586912376,
  2838570616, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2724544825
]⟩

private def group10_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040071670287, group10_pathWords46, 2, [2, 4, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group10_pathWords46.checked 18040071670287 = true from checked_of_cells (cells := group10_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, none, some w1592, some w614, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w419, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, some w3979, some w1375,
  some w79, some w41, none, none, some w17, some w121, some w15, none, none, none, none, some w456,
  none, none, none, some w158, some w111, none, none, some w2170, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1481, some w266, none, some w1036, none, none, none, none,
  none, some w191, some w21, none, none, some w2989, none, none, none, none, none, none,
  some w222, some w23, none, none, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2655, some w5204,
  none, none, none, none, none, some w6421, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12461, none, none, none, none,
  none, some w2115, none, none, none, none, none, none, none, none, none, some w5226
]
private def group10_pathWords47 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 0, 581519452465, 654820256305,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 31763638577, 36344965681,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  0, 0, 43914847554, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 36344965779, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32366470740, 36946650708, 0, 43546867284, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 0, 43914846789, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983070241, 1114081585, 0, 0, 0,
  0, 0, 2744677921, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1114081699, 0,
  0, 0, 0, 0, 2844221971, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2744677924
]⟩

private def group10_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040071670295, group10_pathWords47, 3, [0, 2, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group10_pathWords47.checked 18040071670295 = true from checked_of_cells (cells := group10_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w3075, some w166, some w3, none, none, some w2691, none, none, some w2469, none, none,
  some w26, some w2, some w4016, none, some w422, some w2999, some w228, some w579, none, none, none, some w25,
  some w3077, none, some w2614, some w2837, some w227, some w56, none, none, none, none, some w27, none,
  some w265, none, none, some w419, none, none, none, none, none, some w31, none, some w31392,
  some w2700, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w32373, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w15, none, none, some w607, some w124, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4354, some w564, some w1274, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1840, none,
  none, some w7268, some w5784, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4970, some w5498, some w10058, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4319, some w2529, none, none, none, none, none, none, none, none,
  none, some w24953
]
private def group10_pathWords48 : PathTable 10 := ⟨#[
  0, 181353801025, 217592587585, 298089816865, 0, 0, 517982086465, 0, 0,
  696749876545, 0, 0, 251665994770, 298089816850, 361102805410, 0, 517983327250, 581519358370,
  654820250530, 702637560850, 0, 0, 0, 298089816595, 361090352995, 0, 517981947235,
  581519354515, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517981943380, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690800965, 0, 581491630405, 654818550085, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 696125897095, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 23211909906, 0, 0,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 36343259461, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450742546, 0,
  0, 2302039058, 2587251730, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2271420741, 2557882693, 2721679205, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585867896,
  2719241848, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719241785
]⟩

private def group10_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040071672335, group10_pathWords48, 2, [1, 4, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group10_pathWords48.checked 18040071672335 = true from checked_of_cells (cells := group10_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w974, none, some w59, some w1592, some w614, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w265, none, none, some w419, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, some w1313, some w188,
  some w79, some w41, none, none, some w17, some w121, some w15, none, some w254, none, none, some w456,
  none, none, none, some w158, some w111, none, some w2674, some w2170, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1374, some w1143, none, some w165, none, none, none, none,
  none, some w191, some w21, some w9287, some w160, some w475, none, none, none, none, none, none,
  some w222, some w23, none, none, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w12467,
  some w1106, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1916, none, none, none, none, some w1051,
  none, none, none, none, none, none, none, none, none, some w10058
]
private def group10_pathWords49 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361491887665, 0, 517983327265, 581519452465, 654820256305,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517981943380, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 32366810145, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32373957954,
  0, 0, 43914847554, 0, 0, 0, 18630613539, 23211909651, 0,
  32373884259, 36344965779, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32373880404, 36945606228, 0, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36343226949, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164155425, 1450742561, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742564, 0, 0, 0, 0, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2721679205
]⟩

private def group10_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040071672343, group10_pathWords49, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group10_pathWords49.checked 18040071672343 = true from checked_of_cells (cells := group10_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells50 : List (Option (WordWitness 10)) := [
  none, none, some w166, some w697, some w8004, none, none, none, none, some w2469, none, none,
  some w5600, none, none, none, none, some w2999, none, some w50, none, none, none, some w25,
  some w744, none, none, some w2837, none, some w56, none, none, none, none, some w5058, none,
  none, none, none, some w419, none, none, none, none, none, some w4841, some w31126, none,
  none, some w5089, none, none, none, none, none, none, some w4853, none, none, none,
  none, none, none, none, none, none, none, some w4856, none, none, none, none,
  none, none, none, none, none, none, some w5352, some w446, none, none, none, none,
  none, none, none, none, none, some w5629, none, none, none, none, none, none,
  none, none, none, none, none, none, some w25934, some w116, some w1319, none, none, none,
  none, some w29086, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1463, some w111, none, none, none, none, some w93, none, none,
  none, none, some w656, none, none, none, none, some w1036, none, none, none, none,
  none, none, none, none, none, some w5856, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17225, some w3508,
  some w1106, none, none, none, none, some w2664, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9971, some w2736, none, none, none,
  none, some w6087, none, none, none, none, some w8386, none, none, none, none, some w25006,
  none, none, none, none, none, none, none, none, none, some w25514
]
private def group10_pathWords50 : PathTable 10 := ⟨#[
  0, 0, 217592587585, 298089816625, 362514326065, 0, 0, 0, 0,
  696749876545, 0, 0, 211617810850, 0, 0, 0, 0, 581519358370,
  0, 728121033010, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  581519354515, 0, 728121032995, 0, 0, 0, 0, 371390554900, 0,
  0, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690739525, 517982065765, 0, 0, 696113460805, 0, 0, 0, 0,
  0, 0, 517982065750, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591131657575, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662013499000, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696611334025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13599536705, 18630611745, 22657143585, 0, 0, 0,
  0, 43546867265, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 18916942355, 23211909651, 0,
  0, 0, 0, 45507564563, 0, 0, 0, 0, 23211880980,
  0, 0, 0, 0, 43546867284, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 43546867269, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 965174593, 1182307105, 1450742561, 0, 0,
  0, 0, 2844222785, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1182308899, 1450744355,
  0, 0, 0, 0, 2844222483, 0, 0, 0, 0,
  1450742548, 0, 0, 0, 0, 2721679204, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2838631525
]⟩

private def group10_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17765193769487, group10_pathWords50, 2, [0, 2, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group10_pathWords50.checked 17765193769487 = true from checked_of_cells (cells := group10_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, some w1592, some w614, some w117, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, some w25,
  some w744, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w419, none, none, none, none, none, some w4, some w211, none,
  none, some w5089, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w150, some w116, some w1319, none, none, none,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1463, some w111, none, none, none, none, some w445, none, none,
  none, none, some w156, none, none, none, none, some w1036, none, none, none, none,
  none, none, none, none, none, some w5856, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17224, some w3508,
  some w1106, none, none, none, none, some w1843, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9971, some w2736, none, none, none,
  none, some w12745, none, none, none, none, some w1916, none, none, none, none, some w1943,
  none, none, none, none, none, none, none, none, none, some w3264
]
private def group10_pathWords51 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 581519452465, 654820256305,
  702637560865, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 0, 696113460805, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15442793505, 18630611745, 22657143585, 0, 0, 0,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 18916942355, 23211909651, 0,
  0, 0, 0, 45507559955, 0, 0, 0, 0, 23211880740,
  0, 0, 0, 0, 43546867284, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 43546867269, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 965174305, 1182307105, 1450742561, 0, 0,
  0, 0, 2844222497, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1182308899, 1450744355,
  0, 0, 0, 0, 2844222499, 0, 0, 0, 0,
  1450742564, 0, 0, 0, 0, 2744677972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2744677957
]⟩

private def group10_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040071676439, group10_pathWords51, 2, [0, 2, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group10_pathWords51.checked 18040071676439 = true from checked_of_cells (cells := group10_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w3075, some w166, some w3, none, none, none, none, none, some w2469, none, none,
  some w26, some w2, none, some w845, none, some w2999, some w228, some w579, none, none, none, some w25,
  none, some w1527, none, some w2837, some w227, some w56, none, none, none, none, some w27, none,
  none, some w311, none, some w419, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w11756,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w130, some w116, some w14, none, none, none,
  none, some w2765, none, none, some w613, some w121, some w15, some w5249, some w7340, some w913, some w124, some w88,
  none, none, none, some w158, some w111, some w3655, some w6118, some w881, some w123, some w93, none, none,
  none, none, some w656, some w82, none, some w4595, some w928, some w4623, none, none, none, none,
  none, some w773, some w86, some w958, none, some w11558, none, none, none, none, none, none,
  some w832, some w90, none, some w11586, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17546, none, some w17751,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2529
]
private def group10_pathWords52 : PathTable 10 := ⟨#[
  0, 181353801025, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  696749876545, 0, 0, 251665994770, 298089816850, 0, 434890119730, 0, 581519358370,
  654820250530, 702637560850, 0, 0, 0, 298089816595, 0, 434890119715, 0,
  581519354515, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 0, 696113460820, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 696749855830, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 15729124673, 18630611745, 23211909921, 0, 0, 0,
  0, 43914847553, 0, 0, 15442793490, 18630611730, 23211909906, 27180632370, 31763544482,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27180632483,
  31763540627, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 36828182100, 41391584852, 45418116692, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36946712421, 0, 43546865989, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 0, 43914826838, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2301720148, 0, 2721679124, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2719241848
]⟩

private def group10_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040071701007, group10_pathWords52, 3, [3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group10_pathWords52.checked 18040071701007 = true from checked_of_cells (cells := group10_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w30561, none, some w1592, some w614, some w117, none, none,
  none, some w2, none, none, none, some w745, none, none, none, none, none, some w25,
  none, some w4021, none, some w3716, none, some w0, none, none, none, none, some w7, none,
  none, some w311, none, some w419, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w31302, some w4421, some w7019,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w11315, none, some w1375,
  some w79, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w23, some w1200, some w1390, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w29091, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w751, some w193, some w5225, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1942, some w612, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1991, some w427, none, none, none, none, none, none, none, none,
  none, some w4757
]
private def group10_pathWords53 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434909714545, 0, 581519452465, 654820256305,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 0, 0, 0, 0, 298089816595, 0, 434910103315, 0,
  591132976915, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 0, 696113460820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 580149453910, 654734664790, 702637220950, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 27181422705, 0, 36344965681,
  40926265905, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946650198, 40920884310, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43559317817, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2271560241, 2557891617, 2737067633, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2301699158, 2586911830, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2468632184,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2722457481
]⟩

private def group10_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040071701015, group10_pathWords53, 2, [0, 5, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group10_pathWords53.checked 18040071701015 = true from checked_of_cells (cells := group10_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w3182, none, some w807, some w110, some w13, none, none,
  none, some w2, none, some w1982, none, some w1880, none, some w12, none, none, none, some w25,
  none, none, none, some w2512, none, none, none, none, none, none, some w77, none,
  none, some w311, none, some w419, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w31300, some w3567, some w2406,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w32381, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7320, none, some w526,
  some w80, some w449, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w174, some w3164, some w3176, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w29029, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w250, some w2163, some w10057, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6402, some w1670, some w14738, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1868, some w1595, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group10_pathWords54 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434918561905, 0, 581519514145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 434926880530, 0, 591149754130,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  591129961795, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591147398740, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 580133663830, 654733620310, 728115590230, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696177214360, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 27182930033, 0, 36344969761,
  40926266145, 45507564593, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36945605718, 40920822870, 45507228758, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43511075897, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2271560481, 2557891633, 2721338993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2266117206, 2585867350, 2719193206, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587121272,
  2721339000, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group10_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040071701031, group10_pathWords54, 2, [0, 5, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group10_pathWords54.checked 18040071701031 = true from checked_of_cells (cells := group10_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w3075, some w166, some w3, none, none, none, some w499, none, some w2469, none, none,
  some w26, some w2, none, some w636, none, some w549, some w228, some w579, none, none, none, some w25,
  none, some w458, none, some w11717, some w227, some w56, none, none, none, none, some w27, none,
  none, some w97, none, some w419, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w31321, some w31903, some w3573,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w26038, some w116, some w14, none, none, some w4160,
  some w1299, some w4828, none, none, some w613, some w121, some w15, some w4993, some w7340, some w6135, some w124, some w88,
  none, none, none, some w158, some w111, some w3654, some w6118, some w881, some w13124, some w93, none, none,
  none, none, some w656, some w82, none, some w1285, some w343, some w1526, none, none, none, none,
  none, some w773, some w86, some w27664, some w28558, some w5585, none, none, none, none, none, none,
  some w832, some w90, some w774, some w943, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w29102, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1295,
  none, some w17757, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2529
]
private def group10_pathWords55 : PathTable 10 := ⟨#[
  0, 181353801025, 217592587585, 298089816865, 0, 0, 0, 591147787585, 0,
  696749876545, 0, 0, 251665994770, 298089816850, 0, 434886056050, 0, 591146538610,
  654820250530, 702637560850, 0, 0, 0, 298089816595, 0, 434884807075, 0,
  591136183315, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 696113460820, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 580534867030, 654758319190, 702637282390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 15471174977, 18630611745, 23211909921, 0, 0, 36828570945,
  41391973697, 45418505537, 0, 0, 15442793490, 18630611730, 23211909906, 27180374130, 31763544482,
  36827321970, 40926265650, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27180300435,
  31763540627, 36344959651, 41380369427, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 36827199060, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36283429189, 40922394949, 43914830149, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43610620217, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271559971, 0, 2725663763, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2719241848
]⟩

private def group10_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040071733775, group10_pathWords55, 3, [2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group10_pathWords55.checked 18040071733775 = true from checked_of_cells (cells := group10_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w3075, some w166, some w3, none, none, none, some w2402, none, some w2469, none, none,
  some w26, some w2, none, some w3867, none, some w473, some w228, some w579, none, none, none, some w25,
  none, some w2996, none, some w2560, some w227, some w56, none, none, none, none, some w27, none,
  none, some w426, none, some w419, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w31328, some w2461, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w25897, some w130, some w116, some w14, none, none, some w1902,
  some w4813, some w2765, none, none, some w613, some w121, some w15, none, some w7340, some w3991, some w1091, some w3859,
  none, none, none, some w158, some w111, none, some w6118, some w881, some w123, some w93, none, none,
  none, none, some w656, some w82, none, some w1522, some w1226, some w1036, none, none, none, none,
  none, some w773, some w86, some w27670, some w3676, some w739, none, none, none, none, none, none,
  some w832, some w90, some w761, some w1434, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w29019, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1295,
  none, some w12640, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2529
]
private def group10_pathWords56 : PathTable 10 := ⟨#[
  0, 181353801025, 217592587585, 298089816865, 0, 0, 0, 591132058945, 0,
  696749876545, 0, 0, 251665994770, 298089816850, 0, 434885855650, 0, 591152960530,
  654820250530, 702637560850, 0, 0, 0, 298089816595, 0, 434885007475, 0,
  591129761395, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591129704020, 0, 696113460820, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 580787508310, 654775030870, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11428914497, 15729124673, 18630611745, 23211909921, 0, 0, 36947060033,
  41376245057, 43914847553, 0, 0, 15442793490, 18630611730, 23211909906, 0, 31763544482,
  36833743890, 41397146642, 45423678482, 0, 0, 0, 18630613539, 23211909651, 0,
  31763540627, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 36945753684, 41373890132, 43546867284, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36299219269, 40923439429, 45507354949, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869497, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271559971, 0, 2719241843, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2719241848
]⟩

private def group10_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040071799311, group10_pathWords56, 3, [2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group10_pathWords56.checked 18040071799311 = true from checked_of_cells (cells := group10_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1981, none, some w107, some w614, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w426, none, some w419, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, some w3979, some w1324,
  some w418, some w1469, none, none, some w17, some w121, some w15, none, none, some w246, none, some w456,
  none, none, none, some w158, some w111, some w2537, none, some w2149, some w16, some w92, none, none,
  none, none, some w156, some w22, none, some w1522, some w1226, some w1036, none, none, none, none,
  none, some w191, some w21, some w1218, none, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w523, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w751, some w6408, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1991, some w427, none, none, none, none, none, none, none, none,
  none, some w25013
]
private def group10_pathWords57 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434910103345, 0, 591152960545, 654820256305,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591129704020, 0, 696113460820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 31763638577, 36833743905,
  41397146657, 45423678497, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  36947060034, 0, 43914847554, 0, 0, 0, 18630613539, 23211909651, 27181881459,
  0, 36945811059, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36945753684, 41373890132, 43546867284, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36945606501, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560241, 2474005537, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2468632184,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2722457401
]⟩

private def group10_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040071799319, group10_pathWords57, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group10_pathWords57.checked 18040071799319 = true from checked_of_cells (cells := group10_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w3075, some w166, some w3, none, some w84, none, none, none, some w2469, none, none,
  some w26, some w2, none, some w83, none, some w2999, some w228, some w579, none, none, none, some w25,
  none, some w322, none, some w2837, some w227, some w56, none, none, none, none, some w27, none,
  none, none, none, some w419, none, none, none, none, none, some w31, none, some w694,
  none, none, none, none, none, none, none, none, some w34, none, none, some w4039,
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
  none, none, none, none, none, none, none, none, some w4532, none, none, none,
  none, some w894, some w398, some w9166, none, none, none, none, none, none, none, some w1295,
  some w611, some w8463, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6070, some w10082, none, none, none, none, none, none, none, none,
  none, some w3517
]
private def group10_pathWords58 : PathTable 10 := ⟨#[
  0, 181353801025, 217592587585, 298089816865, 0, 434991899425, 0, 0, 0,
  696749876545, 0, 0, 251665994770, 298089816850, 0, 434991899410, 0, 581519358370,
  654820250530, 702637560850, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  581519354515, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 696113460310, 0, 0, 0,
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
  0, 0, 0, 0, 0, 983069714, 0, 0, 0,
  0, 2271559986, 2557891602, 2744677394, 0, 0, 0, 0, 0,
  0, 0, 2271559971, 2557891603, 2844213539, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586973304,
  2838631544, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736867209
]⟩

private def group10_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040071930383, group10_pathWords58, 2, [1, 2, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group10_pathWords58.checked 18040071930383 = true from checked_of_cells (cells := group10_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w1592, some w614, some w117, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, some w25,
  none, some w322, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w419, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, none, none, some w4039,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w202, some w1216, some w3979, some w1375,
  some w79, some w41, none, none, some w17, some w121, some w203, some w1232, none, none, none, some w456,
  none, none, none, some w158, some w1120, some w1789, none, some w2170, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, none, some w1036, none, none, none, none,
  none, some w191, some w21, some w2338, some w896, some w6163, none, none, none, none, none, none,
  some w222, some w23, none, some w6165, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w751, some w193, some w7819, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1867, some w2435, none, none, none, none, none, none, none, none,
  none, some w1842
]
private def group10_pathWords59 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 581519452465, 654820256305,
  702637560865, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 696113460310, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22675039009, 27186991905, 31763638577, 36344965681,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 22675038994, 27186991890, 0,
  0, 0, 43914847554, 0, 0, 0, 18630613539, 22675038739, 27186993699,
  0, 36344965779, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 43546867284, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36827187045, 41390589797, 43507091269, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 43546866774, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560241, 2557891617, 2744677409, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911864,
  2838570104, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735884169
]⟩

private def group10_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040071930391, group10_pathWords59, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group10_pathWords59.checked 18040071930391 = true from checked_of_cells (cells := group10_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w3075, some w166, some w3, none, none, none, none, none, some w2469, none, none,
  some w26, some w2, none, none, none, some w2999, some w228, some w579, none, none, none, some w25,
  none, none, none, some w2837, some w227, some w56, none, none, none, none, some w27, some w782,
  none, none, none, some w419, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w613, none, none, none, none, some w913, some w124, some w88,
  none, none, none, none, none, none, none, some w27699, some w123, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1745, some w19220,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w23425, none, none, none,
  none, some w894, some w398, some w2488, none, none, none, none, none, none, none, some w1295,
  some w611, some w5794, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24549, some w5502, none, none, none, none, none, none, none, none,
  none, some w14739
]
private def group10_pathWords60 : PathTable 10 := ⟨#[
  0, 181353801025, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  696749876545, 0, 0, 251665994770, 298089816850, 0, 0, 0, 581519358370,
  654820250530, 702637560850, 0, 0, 0, 298089816595, 0, 0, 0,
  581519354515, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15442793490, 0, 0, 0, 0,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 36326943379, 40926265635, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 45418104184,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 965170194, 0, 0, 0,
  0, 2271559986, 2557891602, 2844218386, 0, 0, 0, 0, 0,
  0, 0, 2271559971, 2557891603, 2844218387, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2468431224,
  2736866680, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719242121
]⟩

private def group10_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040072192527, group10_pathWords60, 2, [1, 2, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group10_pathWords60.checked 18040072192527 = true from checked_of_cells (cells := group10_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w1592, some w614, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, some w419, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w302, some w3979, some w11405,
  some w79, some w41, none, none, some w17, some w121, some w15, some w303, none, none, none, some w456,
  none, none, none, some w1052, some w111, some w1121, none, some w2170, some w16, some w333, none, none,
  none, none, some w156, some w1970, none, none, none, some w1036, none, none, none, none,
  none, some w191, some w21, none, none, some w1110, none, none, none, none, none, none,
  some w222, some w23, some w1250, some w5854, none, none, none, none, none, none, none, some w286,
  some w35, some w187, none, none, none, none, none, none, none, none, some w355, some w1771,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w751, some w193, some w1671, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w7799, some w2018, none, none, none, none, none, none, none, none,
  none, some w4125
]
private def group10_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 581519452465, 654820256305,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27238441761, 31763638577, 36327041329,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 27238441746, 0,
  0, 0, 43914847554, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  0, 36344965779, 40926265875, 45507494419, 0, 0, 0, 0, 23211880740,
  27238412580, 0, 0, 0, 43546867284, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390589302, 43507091286, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45417121144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560241, 2557891617, 2844218401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2467448184,
  2735883640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067913
]⟩

private def group10_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040072192535, group10_pathWords61, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group10_pathWords61.checked 18040072192535 = true from checked_of_cells (cells := group10_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w3075, some w30163, some w3, none, none, none, none, some w443, some w3011, none, none,
  some w26, some w2, none, none, some w624, some w2999, some w527, some w579, none, none, none, some w25,
  none, none, some w417, some w2837, some w32044, some w56, none, none, none, none, some w27, none,
  none, none, some w62, some w659, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w31843, some w3009, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w32419, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w613, none, none, none, some w5003, some w913, some w124, none,
  none, none, none, none, none, none, some w3530, some w881, some w123, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w870,
  some w113, none, none, none, none, none, none, none, none, none, some w972, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w7761, none, none, none,
  some w12537, some w894, some w398, none, none, none, none, none, none, none, some w5771, some w1295,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17492, some w8422, none, none, none, none, none, none, none,
  none, none, some w7800
]
private def group10_pathWords62 : PathTable 10 := ⟨#[
  0, 181353801025, 247539918145, 298089816865, 0, 0, 0, 0, 662272697665,
  726697207105, 0, 0, 251665994770, 298089816850, 0, 0, 508216715650, 581519358370,
  662251595650, 702637560850, 0, 0, 0, 298089816595, 0, 0, 508216641955,
  581519354515, 662103806995, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 653542901095, 702631986535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 698056261945,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15442793490, 0, 0, 0, 31763544450,
  36344959906, 40926265650, 0, 0, 0, 0, 0, 0, 0,
  31763540115, 36344959651, 40926265635, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 826632066, 0, 0, 0,
  1985221538, 2271559986, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 1985221283, 2271559971, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2184267111, 2468431207, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2467583608
]⟩

private def group10_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040075862543, group10_pathWords62, 2, [1, 2, 6, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group10_pathWords62.checked 18040075862543 = true from checked_of_cells (cells := group10_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w30110, some w166, some w3, none, none, none, none, some w3722, some w2469, none, none,
  some w26, some w2, none, none, some w5068, some w2999, some w354, some w2405, none, none, none, some w25,
  none, none, some w4197, some w2837, some w3319, some w56, none, none, none, none, some w27, none,
  none, none, some w215, some w419, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w3437, some w408, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w32375, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w613, none, none, none, some w7340, some w913, some w2815, none,
  none, none, none, none, none, none, some w6118, some w881, some w123, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w870,
  some w657, none, none, none, none, none, none, none, none, none, some w972, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w11045, none, none, none,
  some w12537, some w894, some w398, none, none, none, none, none, none, none, some w5771, some w1295,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w10012, some w8422, none, none, none, none, none, none, none,
  none, none, some w7800
]
private def group10_pathWords63 : PathTable 10 := ⟨#[
  0, 182863750465, 217592587585, 298089816865, 0, 0, 0, 0, 662021039425,
  696749876545, 0, 0, 251665994770, 298089816850, 0, 0, 508216707490, 581519358370,
  662372242450, 726796751890, 0, 0, 0, 298089816595, 0, 0, 508216650115,
  581519354515, 661983160195, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 661982312020, 696113460820, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 653810287975, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696125913145,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15442793490, 0, 0, 0, 31763544482,
  36344959906, 39601984530, 0, 0, 0, 0, 0, 0, 0,
  31763540627, 36344959651, 40926265635, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 40854701415, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 947278866, 0, 0, 0,
  1985221538, 2271559986, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 1985221283, 2271559971, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2199995751, 2468431207, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2467583608
]⟩

private def group10_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040080056847, group10_pathWords63, 2, [1, 2, 6, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group10_pathWords63.checked 18040080056847 = true from checked_of_cells (cells := group10_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch25 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group10_seed0, group10_seed1, group10_seed2, group10_seed3, group10_seed4, group10_seed5, group10_seed6, group10_seed7, group10_seed8, group10_seed9, group10_seed10, group10_seed11, group10_seed12, group10_seed13, group10_seed14, group10_seed15, group10_seed16, group10_seed17, group10_seed18, group10_seed19, group10_seed20, group10_seed21, group10_seed22, group10_seed23, group10_seed24, group10_seed25, group10_seed26, group10_seed27, group10_seed28, group10_seed29, group10_seed30, group10_seed31, group10_seed32, group10_seed33, group10_seed34, group10_seed35, group10_seed36, group10_seed37, group10_seed38, group10_seed39, group10_seed40, group10_seed41, group10_seed42, group10_seed43, group10_seed44, group10_seed45, group10_seed46, group10_seed47, group10_seed48, group10_seed49, group10_seed50, group10_seed51, group10_seed52, group10_seed53, group10_seed54, group10_seed55, group10_seed56, group10_seed57, group10_seed58, group10_seed59, group10_seed60, group10_seed61, group10_seed62, group10_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end
