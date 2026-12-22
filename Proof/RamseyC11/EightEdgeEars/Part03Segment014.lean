module
import all RamseyC11.EightEdgeEars.Part01
import all RamseyC11.CliqueEarChecking

import all RamseyC11.EightEdgeEars.Part03Segment013


section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group27_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, some w2089, none, some w152, none, none, none,
  some w26, some w2, some w769, none, some w2088, some w5078, some w151, some w50, none, none, none, some w25,
  some w1010, none, some w4641, some w5077, some w541, some w56, none, none, none, none, some w27, none,
  none, none, none, some w461, none, none, none, none, none, some w31, none, some w846,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, some w15118, some w290,
  some w3850, none, none, none, none, some w683, some w15, some w2076, some w1846, some w292, some w124, some w88,
  none, none, none, some w678, some w111, some w2288, some w1817, some w957, some w123, some w93, none, none,
  none, none, some w563, some w82, none, some w1272, none, some w1588, none, none, none, none,
  none, some w675, some w1402, some w5555, none, some w1203, none, none, none, none, none, none,
  some w725, some w90, none, none, none, none, none, none, none, none, none, some w781,
  some w113, some w6164, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w17329, none, none, some w6853,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1686
]
private def group27_pathWords0 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 517918204705, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 0, 517918204690, 581519970610,
  654820287250, 728121033010, 0, 0, 0, 298089816595, 371390562595, 0, 517918204435,
  581519970595, 654820286995, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 32369887777, 36344996641,
  40926267937, 0, 0, 0, 0, 18630611250, 23211909906, 27793178930, 32369885490,
  36344996626, 40926265650, 45507564562, 0, 0, 0, 18630611235, 23211909651, 27793178915,
  32369885475, 36344996371, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 36349555220, 0, 43513312852, 0, 0, 0, 0,
  0, 27793170757, 31837069637, 36349550917, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43507870087, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1452949795,
  0, 0, 2271846931, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309169477
]⟩

private def group27_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18597612110351, group27_pathWords0, 3, [2, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group27_pathWords0.checked 18597612110351 = true from checked_of_cells (cells := group27_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w24, some w4834, some w3, some w592, none, some w2089, some w2091, some w152, some w13, none, none,
  none, some w2, some w591, none, some w2088, some w2090, some w151, some w12, none, none, none, some w25,
  none, none, some w4641, none, some w541, none, none, none, none, none, some w77, none,
  none, none, none, some w419, none, none, none, none, none, some w66, none, some w416,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w14, some w1142, some w902, some w7367,
  some w80, some w449, none, none, some w6090, some w121, some w15, some w1128, some w917, some w7366, some w85, some w204,
  none, none, none, some w158, some w111, none, some w11378, some w957, some w2079, none, none, none,
  none, none, some w264, some w168, none, some w1520, none, some w1036, none, none, none, none,
  none, some w308, some w1480, some w2755, none, some w1110, none, none, none, none, none, none,
  some w336, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, some w2763, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w11107, some w1021, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3958
]
private def group27_pathWords1 : PathTable 10 := ⟨#[
  0, 182946518065, 247084698145, 298089816865, 371390563105, 0, 517918204705, 581519971105, 654820287265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 0, 517918204690, 581519971090,
  654820287250, 728121033490, 0, 0, 0, 298089816595, 0, 0, 517918204435,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 581592814405, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 23211909921, 27793179425, 32369885985, 36349559585,
  40926266145, 45507564593, 0, 0, 15442793634, 18630611730, 23211909906, 27793179410, 32369885970,
  36349559570, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  32369887779, 36344996371, 40926267939, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36349550900, 0, 43546867284, 0, 0, 0, 0,
  0, 27793171269, 31837000517, 36349551429, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43541424519, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1989821202, 2271560466, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309178727
]⟩

private def group27_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18598417416743, group27_pathWords1, 3, [1, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group27_pathWords1.checked 18598417416743 = true from checked_of_cells (cells := group27_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w592, none, some w2089, some w70, some w152, some w13, none, none,
  none, some w2, some w591, none, some w2088, some w69, some w151, some w12, none, none, none, some w25,
  some w4019, none, some w4641, some w255, some w541, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, none, some w416,
  none, some w1151, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w1156, some w1142, some w902, some w7367,
  some w80, some w449, none, none, some w183, some w51, some w1174, some w1128, some w917, some w7366, some w85, some w204,
  none, none, none, some w158, some w111, some w7330, some w1432, some w957, some w2079, none, none, none,
  none, none, some w264, some w168, none, some w1520, none, none, none, none, none, none,
  none, some w308, some w1480, some w2755, none, some w3683, none, none, none, none, none, none,
  some w336, some w174, none, some w2818, none, none, none, none, none, none, none, some w385,
  some w167, some w2763, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w11107, some w1021, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3958
]
private def group27_pathWords2 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390563105, 0, 517918204705, 581519909665, 654820287265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 0, 517918204690, 581519909650,
  654820287250, 728121033490, 0, 0, 0, 298089816595, 371390194195, 0, 517918204435,
  581519909395, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 581592814405, 0, 696108287845, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211885345, 27793179425, 32369885985, 36349559585,
  40926266145, 45507564593, 0, 0, 14049315234, 18630613554, 23211885330, 27793179410, 32369885970,
  36349559570, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27792810515,
  31764095507, 36344996371, 40926267939, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36349550900, 0, 0, 0, 0, 0, 0,
  0, 27793171269, 31837000517, 36349551429, 0, 43541694309, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 43506767990, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43541424519, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1989821202, 2271560466, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309178727
]⟩

private def group27_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18599491158567, group27_pathWords2, 3, [1, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group27_pathWords2.checked 18599491158567 = true from checked_of_cells (cells := group27_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w1235, some w592, some w1262, none, some w31571, some w9474, some w13, none, none,
  none, some w1234, some w591, some w1261, none, none, none, some w12, none, none, none, some w25,
  none, none, none, some w4646, some w541, none, none, none, none, none, some w77, some w490,
  none, some w31570, some w6570, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1093, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1704, some w18161, none, none, none, some w914,
  some w80, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1269, none, none, none, some w957, some w8568, none, none, none,
  none, none, none, none, none, some w12997, some w28429, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1129, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23415, some w7766,
  none, none, none, some w250, some w2327, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12470, none, none, none, some w14635,
  some w24627, none, none, none, none, none, none, none, none, some w3956, some w24625, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6861
]
private def group27_pathWords3 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 320385471265, 371390563105, 444690879265, 0, 590395689505, 654820198945,
  728121033505, 0, 0, 0, 320385471250, 371390563090, 444690879250, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  590395777555, 654820286995, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  0, 590395675300, 654820184740, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 14049319457, 20022973217, 0, 0, 0, 36899734305,
  40926266145, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 18630681107, 0, 0,
  0, 36344996371, 40639963667, 0, 0, 0, 0, 0, 0,
  0, 0, 36400403284, 40639861412, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 895982113, 1164417569, 0, 0, 0,
  2271560481, 2539995937, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164417571, 0,
  0, 0, 2271562275, 2539997731, 0, 0, 0, 0, 0,
  0, 0, 0, 2275025204, 2539991716, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586007160
]⟩

private def group27_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18331055702823, group27_pathWords3, 2, [0, 2, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group27_pathWords3.checked 18331055702823 = true from checked_of_cells (cells := group27_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w592, none, some w2361, some w19658, some w2615, some w13, none, none,
  none, none, some w591, none, some w2360, some w19657, none, some w12, none, none, none, some w25,
  none, none, none, some w4646, some w541, none, none, none, none, none, some w77, none,
  some w265, some w4412, none, none, none, none, none, none, none, some w66, none, some w31567,
  some w4860, none, none, none, none, none, none, none, some w74, some w1093, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w2881, some w11302, some w1142, some w18532, some w914,
  some w80, some w982, none, none, some w183, some w2880, some w11301, some w1128, some w18531, some w988, some w85, some w1015,
  none, none, none, some w1269, some w111, none, none, some w957, some w8568, none, none, none,
  none, none, some w1617, some w168, some w6128, some w1143, some w8576, none, none, none, none, none,
  none, some w1870, some w169, some w1848, some w28427, none, none, none, none, none, none, none,
  some w1977, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, some w2327, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4319
]
private def group27_pathWords4 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 371390563105, 0, 517984314145, 582408823585, 654820287025,
  728121033505, 0, 0, 0, 0, 371390563090, 0, 517984314130, 582408823570,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  590395777555, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 582406452820, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 590393453125, 654817962565, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 20024091425, 23212999457, 27793179425, 32653009697, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315234, 20024091410, 23212999442, 27793179410, 32653009682,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 23211909651, 0,
  0, 36344996371, 40639963667, 0, 0, 0, 0, 0, 23212990772,
  27793170740, 32650638932, 36945606228, 40926122660, 0, 0, 0, 0, 0,
  0, 27810468677, 32373871429, 36400403269, 40637639237, 0, 0, 0, 0,
  0, 0, 0, 32650638422, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 2539995937, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585867896
]⟩

private def group27_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18331055706663, group27_pathWords4, 3, [0, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group27_pathWords4.checked 18331055706663 = true from checked_of_cells (cells := group27_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w592, none, none, some w2093, some w152, some w13, none, none,
  none, some w2, some w591, none, none, some w2092, some w151, some w12, none, none, none, some w25,
  some w744, none, none, some w4646, some w541, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, some w1405, some w9453,
  none, none, none, none, none, none, none, none, some w74, some w1093, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, none, none, none, none, none, some w914,
  some w80, some w982, none, none, none, none, none, none, none, some w988, some w85, some w1015,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2171, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, some w12448, none, none,
  none, none, none, some w250, some w2327, some w10091, none, none, none, none, none, none,
  none, some w1021, some w6067, some w11221, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w7278, some w14734, none, none, none, none, none, none, none, none,
  none, some w24940
]
private def group27_pathWords5 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390563105, 0, 0, 590395777825, 654820287265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 0, 0, 590395777810,
  654820287250, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  590395777555, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 582406452325, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 0, 0, 0, 0,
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
  0, 0, 0, 0, 0, 0, 0, 41373877880, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714564657, 0, 0, 0, 0, 0,
  2271560481, 2539995937, 2843099937, 0, 0, 0, 0, 0, 0,
  0, 2271560466, 2539995922, 2843099922, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586003064,
  2719172216, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719172217
]⟩

private def group27_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18605933617703, group27_pathWords5, 2, [0, 1, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group27_pathWords5.checked 18605933617703 = true from checked_of_cells (cells := group27_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, some w2093, some w152, none, none, none,
  some w26, some w2, some w769, some w6192, none, some w2092, some w151, some w50, none, none, none, some w25,
  some w1010, some w5608, none, some w4646, some w541, some w56, none, none, none, none, some w27, none,
  none, some w311, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w1058, some w11736, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w369, none, none, none, some w290,
  none, none, none, none, some w1740, some w377, none, none, none, some w292, none, none,
  none, none, none, some w1269, none, none, none, some w957, none, none, none, none,
  none, none, none, none, none, some w2296, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17208, some w14472, some w7766,
  none, none, none, some w14634, none, none, none, none, some w11047, some w14505, none, none,
  none, some w2587, none, none, none, none, none, some w14504, none, none, none, some w4316,
  none, none, none, none, none, none, none, none, none, some w6060
]
private def group27_pathWords6 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 590395777825, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 435043201330, 0, 590395777810,
  654820287250, 728121033010, 0, 0, 0, 298089816595, 371390562595, 435043201315, 0,
  590395777555, 654820286995, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 654734173270, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630681377, 0, 0, 0, 36344996641,
  0, 0, 0, 0, 15728006162, 18630681362, 0, 0, 0,
  36344996626, 0, 0, 0, 0, 0, 18630681107, 0, 0,
  0, 36344996371, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 36945622612, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714564929, 983000385, 1164417569, 0, 0, 0,
  2271562273, 0, 0, 0, 0, 977626898, 1251504434, 0, 0,
  0, 2306233362, 0, 0, 0, 0, 0, 1251504419, 0,
  0, 0, 2306233363, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2275029524
]⟩

private def group27_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18605933642255, group27_pathWords6, 2, [0, 1, 2, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group27_pathWords6.checked 18605933642255 = true from checked_of_cells (cells := group27_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w592, some w1927, none, some w1752, some w152, some w13, none, none,
  none, some w2, some w591, some w1926, none, some w1751, some w151, some w12, none, none, none, some w25,
  none, none, none, some w4646, some w541, none, none, none, none, none, some w77, none,
  none, some w426, none, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1093, some w5626, none,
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
  none, none, none, none, none, none, none, none, none, some w17203, none, none,
  none, none, none, some w250, some w2327, some w5507, none, none, none, none, none, none,
  none, some w1021, some w6067, some w8445, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1868, some w1595, none, none, none, none, none, none, none, none,
  none, some w5224
]
private def group27_pathWords7 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390563105, 435043201825, 0, 591167648545, 654820287265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 435043201810, 0, 591167648530,
  654820287250, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  590395777555, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591129704020, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 654765630550, 0, 0, 0, 0,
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
  0, 0, 0, 709191473, 0, 0, 0, 0, 0,
  2271560481, 2539995937, 2757128993, 0, 0, 0, 0, 0, 0,
  0, 2271560466, 2539995922, 2757128978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587121272,
  2721339000, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2721339001
]⟩

private def group27_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18605933740583, group27_pathWords7, 2, [0, 1, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group27_pathWords7.checked 18605933740583 = true from checked_of_cells (cells := group27_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w592, some w7446, none, some w19672, some w2615, some w13, none, none,
  none, none, some w591, none, none, none, none, some w12, none, none, none, some w25,
  none, some w322, none, some w4646, some w541, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, none, some w967,
  none, none, none, none, none, none, none, none, some w74, some w1093, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w209, some w11302, some w1142, none, some w914,
  some w80, some w982, none, none, some w183, none, some w11301, some w1128, none, some w988, some w85, some w1015,
  none, none, none, some w1269, some w1120, some w7321, none, some w957, some w8568, none, none, none,
  none, none, some w1617, some w168, none, none, none, none, none, none, none, none,
  none, some w1870, some w169, some w1848, some w2299, none, none, none, none, none, none, none,
  some w1977, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w17303, some w23912, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w14562, none, some w2111, none, none, none, none,
  none, none, none, none, none, some w3957
]
private def group27_pathWords8 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 371390563105, 434991899185, 0, 590395777585, 654820287025,
  728121033505, 0, 0, 0, 0, 371390563090, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  590395777555, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 591129692005, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 18630613537, 23212999457, 27793179425, 0, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315234, 0, 23212999442, 27793179410, 0,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 22675038739, 27187061267,
  0, 36344996371, 40639963667, 0, 0, 0, 0, 0, 23212990772,
  27793170740, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27810468677, 32373871429, 36400403269, 41373878117, 0, 0, 0, 0,
  0, 0, 0, 32650638422, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1417189921, 1738162977, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1738154821, 0, 2309100357, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309108822
]⟩

private def group27_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18331055964711, group27_pathWords8, 3, [0, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group27_pathWords8.checked 18331055964711 = true from checked_of_cells (cells := group27_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w592, some w5063, none, some w2093, some w152, some w13, none, none,
  none, some w2, some w591, some w5062, none, some w2092, some w151, some w12, none, none, none, some w25,
  none, none, none, some w4646, some w541, none, none, none, none, none, some w77, some w1162,
  none, none, none, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1093, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, none, none, none, none, none, some w914,
  some w80, some w982, none, none, none, none, none, none, none, some w988, some w85, some w1015,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, some w23383, none, none,
  none, none, none, some w250, some w2327, some w8456, none, none, none, none, none, none,
  none, some w1021, some w6067, some w17921, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w8435, some w10056, none, none, none, none, none, none, none, none,
  none, some w12639
]
private def group27_pathWords9 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390563105, 435815072545, 0, 590395777825, 654820287265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 435815072530, 0, 590395777810,
  654820287250, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  590395777555, 654820286995, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 0, 0, 0, 0,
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
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714560561, 0, 0, 0, 0, 0,
  2271560481, 2539995937, 2843034401, 0, 0, 0, 0, 0, 0,
  0, 2271560466, 2539995922, 2843034386, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586002808,
  2719171960, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719171961
]⟩

private def group27_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18605934133799, group27_pathWords9, 2, [0, 1, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group27_pathWords9.checked 18605934133799 = true from checked_of_cells (cells := group27_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w2086, none, none, some w19605, some w2093, some w152, none, none, none,
  some w26, some w2085, some w30444, none, some w19604, some w2092, some w151, some w50, none, none, none, none,
  some w30443, none, none, none, none, some w56, none, none, none, none, some w6978, none,
  none, none, none, none, none, none, none, none, none, some w6987, some w944, some w6996,
  none, none, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, some w7012, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w6583, none, none, none, none, none, none,
  none, none, none, none, none, some w3384, some w130, some w369, some w4142, none, some w3399, some w290,
  some w3674, none, none, none, some w1740, some w377, some w4141, some w26962, some w3664, some w292, some w3673, some w88,
  none, none, none, none, some w26498, some w26961, some w27457, some w2758, some w123, some w93, none, none,
  none, none, some w1900, some w10160, some w1672, some w11402, none, none, none, none, none, none,
  none, some w2019, some w86, some w1978, none, none, none, none, none, none, none, none,
  some w2121, some w90, none, none, none, none, none, none, none, none, none, some w268,
  some w113, some w2452, none, none, none, none, none, none, none, none, some w1576, some w114,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17503, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w12626
]
private def group27_pathWords10 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298105545505, 0, 0, 521944736545, 590395777825, 654820287265,
  0, 0, 0, 251665994770, 298105545490, 371642220850, 0, 521944736530, 590395777810,
  654820287250, 728121033010, 0, 0, 0, 0, 371642220835, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371642216980, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  448717332805, 509115310405, 577566351685, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 700637866135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637866105,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9572934977, 15729124673, 18630681377, 23227638561, 0, 32318464801, 36344996641,
  40639963937, 0, 0, 0, 15728006162, 18630681362, 23227638546, 28044837170, 32318464786,
  36344996626, 40639963922, 45507564562, 0, 0, 0, 0, 23227638803, 28044837155,
  32621543715, 36899733795, 40926265635, 45507564563, 0, 0, 0, 0, 23212995092,
  28044833300, 31819706900, 36097896980, 0, 0, 0, 0, 0, 0,
  0, 27810537797, 32373940549, 36400472389, 0, 0, 0, 0, 0,
  0, 0, 0, 32651744342, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43789866631, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2253693714, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586920296
]⟩

private def group27_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18468561764879, group27_pathWords10, 3, [1, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group27_pathWords10.checked 18468561764879 = true from checked_of_cells (cells := group27_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w24, some w4834, some w3, some w592, none, none, some w2091, some w152, some w13, none, none,
  none, some w2, some w591, none, none, some w2090, some w151, some w12, none, none, none, some w25,
  none, none, none, some w4646, some w541, none, none, none, none, none, some w77, none,
  none, none, none, some w419, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1093, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w26028, some w116, some w11302, some w1142, some w3833, some w914,
  some w80, some w982, none, none, some w6090, some w121, some w11301, some w1128, some w3661, some w988, some w85, some w1015,
  none, none, none, some w1269, some w111, none, none, some w957, some w8568, none, none, none,
  none, none, some w1617, some w168, none, none, none, some w1036, none, none, none, none,
  none, some w1870, some w169, some w1848, none, some w1110, none, none, none, none, none, none,
  some w1977, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, some w2327, some w4556, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1868, some w1595, none, none, none, none, none, none, none, none,
  none, some w5224
]
private def group27_pathWords11 : PathTable 10 := ⟨#[
  0, 182946518065, 247084698145, 298089816865, 371390563105, 0, 0, 581519971105, 654820287265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 0, 0, 581519971090,
  654820287250, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  590395777555, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 15424899617, 18630611745, 23212999457, 27793179425, 31764157217, 36899734305,
  40926266145, 45489668897, 0, 0, 15442793634, 18630611730, 23212999442, 27793179410, 31764157202,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 23211909651, 0,
  0, 36344996371, 40639963667, 0, 0, 0, 0, 0, 23212990772,
  27793170740, 0, 0, 0, 43546867284, 0, 0, 0, 0,
  0, 27810468677, 32373871429, 36400403269, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32650638422, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 2539995937, 2843104305, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587121272,
  2721339000, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2721339001
]⟩

private def group27_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18607007351335, group27_pathWords11, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group27_pathWords11.checked 18607007351335 = true from checked_of_cells (cells := group27_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, some w1713, none, none, some w2093, some w152, none, none, none,
  some w26, some w2, some w1712, none, none, some w2092, some w151, some w50, none, none, none, some w25,
  some w4019, none, none, some w4646, some w541, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  none, some w825, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w369, some w12829, some w3396, some w320, some w290,
  some w3674, none, none, none, some w1740, some w377, some w12828, some w3395, some w328, some w292, some w3673, some w88,
  none, none, none, some w1269, some w18207, some w7330, some w1432, some w957, some w8568, some w93, none, none,
  none, none, some w1900, some w82, none, none, none, none, none, none, none, none,
  none, some w2019, some w86, some w1978, none, some w5855, none, none, none, none, none, none,
  some w2121, some w90, none, some w1770, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14472, none,
  none, none, none, some w24324, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w24323
]
private def group27_pathWords12 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 371390194465, 0, 0, 590395777825, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390194450, 0, 0, 590395777810,
  654820287250, 728121033010, 0, 0, 0, 298089816595, 371390194195, 0, 0,
  590395777555, 654820286995, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630681377, 23212630817, 27792810785, 31764095777, 36344996641,
  40639963937, 0, 0, 0, 15728006162, 18630681362, 23212630802, 27792810770, 31764095762,
  36344996626, 40639963922, 45507564562, 0, 0, 0, 18630681107, 23212630547, 27792810515,
  31764095507, 36344996371, 40639963667, 45507564563, 0, 0, 0, 0, 23212995092,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27810537797, 32373940549, 36400472389, 0, 43508139877, 0, 0, 0,
  0, 0, 0, 32651744342, 36946711638, 0, 43789883510, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983000385, 0, 0, 0, 0,
  2274665249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2274664979
]⟩

private def group27_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18608081093135, group27_pathWords12, 3, [0, 2, 7]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group27_pathWords12.checked 18608081093135 = true from checked_of_cells (cells := group27_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w592, none, none, some w2093, some w152, some w13, none, none,
  none, some w2, some w591, none, none, some w2092, some w151, some w12, none, none, none, some w25,
  some w4019, none, none, some w4646, some w541, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, none, none,
  none, some w1151, none, none, none, none, none, none, some w74, some w1093, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w369, some w1156, some w1142, some w320, some w914,
  some w80, some w982, none, none, some w183, some w377, some w1174, some w1128, some w328, some w988, some w85, some w1015,
  none, none, none, some w1269, some w18207, some w7330, some w1432, some w957, some w8568, none, none, none,
  none, none, some w1617, some w168, none, none, none, none, none, none, none, none,
  none, some w1870, some w169, some w1848, none, some w3683, none, none, none, none, none, none,
  some w1977, some w174, none, some w2818, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1021, some w6067, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1868
]
private def group27_pathWords13 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390563105, 0, 0, 590395777825, 654820287265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 0, 0, 590395777810,
  654820287250, 728121033490, 0, 0, 0, 298089816595, 371390194195, 0, 0,
  590395777555, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 696108287845, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 18630681377, 23211885345, 27793179425, 31764095777, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315234, 18630681362, 23211885330, 27793179410, 31764095762,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 23212630547, 27792810515,
  31764095507, 36344996371, 40639963667, 0, 0, 0, 0, 0, 23212990772,
  27793170740, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27810468677, 32373871429, 36400403269, 0, 43541694309, 0, 0, 0,
  0, 0, 0, 32650638422, 36945605718, 0, 43506767990, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2271560466, 2539995922, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587121272
]⟩

private def group27_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18608081093159, group27_pathWords13, 3, [1, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group27_pathWords13.checked 18608081093159 = true from checked_of_cells (cells := group27_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w2089, some w2093, some w152, none, none, none,
  some w26, some w2, some w769, none, some w2088, some w2092, some w151, some w50, none, none, none, none,
  some w1010, none, none, none, none, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w846,
  none, none, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, some w8745, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3384, some w130, some w369, some w14, none, some w18527, some w290,
  some w3674, none, none, none, some w1740, some w377, some w15, some w2076, some w18526, some w292, some w3673, some w88,
  none, none, none, none, some w1598, some w2288, some w1817, some w2758, some w123, some w93, none, none,
  none, none, some w1900, some w82, none, some w1272, none, none, none, none, none, none,
  none, some w2019, some w1402, some w1978, none, none, none, none, none, none, none, none,
  some w2121, some w90, none, none, none, none, none, none, none, none, none, some w268,
  some w113, some w3548, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4309, none,
  none, some w2243, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1686
]
private def group27_pathWords14 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517918204705, 590395777825, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 0, 517918204690, 590395777810,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562595, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637866360, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9572934977, 15729124673, 18630681377, 23211909921, 0, 32586900257, 36344996641,
  40639963937, 0, 0, 0, 15728006162, 18630681362, 23211909906, 27793178930, 32586900242,
  36344996626, 40639963922, 45507564562, 0, 0, 0, 0, 23211910163, 27793178915,
  32369885475, 36899733795, 40926265635, 45507564563, 0, 0, 0, 0, 23212995092,
  27793175060, 0, 36349555220, 0, 0, 0, 0, 0, 0,
  0, 27810537797, 31837069637, 36400472389, 0, 0, 0, 0, 0,
  0, 0, 0, 32651744342, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43776305543, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450812178, 0,
  0, 2271847186, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309169477
]⟩

private def group27_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18477084590607, group27_pathWords14, 3, [1, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group27_pathWords14.checked 18477084590607 = true from checked_of_cells (cells := group27_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w592, none, some w11697, some w19672, some w2615, some w13, none, none,
  none, none, some w591, none, none, none, none, some w12, none, none, none, some w25,
  none, none, some w4641, some w4646, some w541, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, none, some w416,
  none, none, none, none, none, none, none, none, some w74, some w1093, none, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, some w5363, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w209, some w11302, some w1142, some w902, some w914,
  some w80, some w982, none, none, some w183, none, some w11301, some w1128, some w917, some w988, some w85, some w1015,
  none, none, none, some w1269, some w111, none, some w27447, some w957, some w8568, none, none, none,
  none, none, some w1617, some w168, none, some w1520, none, none, none, none, none, none,
  none, some w1870, some w1480, some w1848, none, none, none, none, none, none, none, none,
  some w1977, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, some w2763, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w11077, none, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2111
]
private def group27_pathWords15 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 371390563105, 0, 517918204465, 590395777585, 654820287025,
  728121033505, 0, 0, 0, 0, 371390563090, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 517918204435,
  590395777555, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 581592814405, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108018040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 18630613537, 23212999457, 27793179425, 32369885985, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315234, 0, 23212999442, 27793179410, 32369885970,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 23211909651, 0,
  32586899987, 36344996371, 40639963667, 0, 0, 0, 0, 0, 23212990772,
  27793170740, 0, 36349550900, 0, 0, 0, 0, 0, 0,
  0, 27810468677, 31837000517, 36400403269, 0, 0, 0, 0, 0,
  0, 0, 0, 32650638422, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43541424519, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1452950305, 0, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309100357
]⟩

private def group27_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18339645637159, group27_pathWords15, 3, [0, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group27_pathWords15.checked 18339645637159 = true from checked_of_cells (cells := group27_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w632, some w1, some w241, some w11658, some w231, some w59, none, some w1380, some w11, none, none,
  some w26, some w240, some w11657, some w788, some w422, none, some w8060, some w50, none, none, none, some w11633,
  none, some w63, none, none, none, some w0, none, none, none, none, some w5884, some w5064,
  some w5894, none, some w550, some w580, none, none, none, none, none, some w2997, none, none,
  none, some w10482, none, none, none, none, none, none, some w225, none, none, none,
  none, none, none, none, none, none, none, some w331, none, none, none, none,
  none, none, none, none, none, none, some w567, none, none, none, none, none,
  none, none, none, none, none, some w909, none, none, none, none, none, none,
  none, none, none, none, none, some w12756, some w213, some w6444, some w2492, some w987, some w3161, some w188,
  some w353, some w41, none, none, some w17, some w3823, some w2491, some w1343, some w3160, some w607, some w363, some w88,
  none, none, none, some w12779, none, some w2749, some w424, none, some w16, some w176, none, none,
  none, none, some w12846, some w82, some w12948, some w10247, some w1116, some w546, none, none, none, none,
  none, some w146, some w5261, none, some w13110, some w897, none, none, none, none, none, none,
  some w12947, some w3406, none, none, none, none, none, none, none, none, none, some w13046,
  some w3168, none, none, none, none, none, none, none, none, none, some w11532, some w2990,
  none, none, none, none, none, none, none, none, none, some w13198, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14722, some w4762,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25287
]
private def group27_pathWords16 : PathTable 10 := ⟨#[
  0, 156138763825, 251665994785, 299196965665, 389104939585, 444690940465, 517983327265, 0, 654818563105,
  728121033265, 0, 0, 251665994770, 299196965650, 389104939330, 444690940210, 517983327250, 0,
  654818563090, 728121033010, 0, 0, 0, 279804741475, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 389104939540, 444690932500,
  517985415700, 0, 654820651540, 728121025300, 0, 0, 0, 0, 0,
  444690797605, 0, 0, 0, 728120890405, 0, 0, 0, 0,
  0, 0, 517985280310, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591183090535, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662836426360, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 709778171785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10109875761, 15729124641, 18699810353, 24319058721, 27793183777, 32374088481, 36946990113,
  40926290721, 45507564577, 0, 0, 15729124674, 18699810354, 24319058706, 27793183762, 32374088466,
  36946990098, 40926290706, 45507564562, 0, 0, 0, 17811736419, 0, 27793183251,
  32374080019, 0, 40926265875, 45507564051, 0, 0, 0, 0, 24319058708,
  27793175060, 32374072084, 36949078548, 40926257940, 45507555860, 0, 0, 0, 0,
  0, 27793174821, 32373937189, 0, 40926123045, 45507555621, 0, 0, 0,
  0, 0, 0, 32374071606, 36948943158, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36948808551, 41427276647, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41425122936, 44361135736,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44326676361, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2589340180, 2844222228, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2770560905
]⟩

private def group27_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001070604959, group27_pathWords16, 3, [3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group27_pathWords16.checked 19001070604959 = true from checked_of_cells (cells := group27_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w30075, some w1, some w30240, some w137, some w100, some w3873, none, some w4423, some w2624, none, none,
  none, some w30239, some w136, none, none, none, some w4422, some w2623, none, none, none, none,
  some w5605, some w63, some w5895, none, none, some w0, none, none, none, none, some w7, some w852,
  none, none, some w122, some w67, none, none, none, none, none, some w4, some w211, none,
  some w5906, some w3012, none, none, none, none, none, none, some w31160, none, none, none,
  none, none, none, none, none, none, none, some w31703, none, none, none, none,
  none, none, none, none, none, none, some w32230, none, none, none, none, none,
  none, none, none, none, none, some w32671, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w1601, some w281, some w7907,
  some w5032, some w141, none, none, some w17, some w359, some w15, some w1600, some w6922, some w8532, some w4807, some w142,
  none, none, none, none, some w10134, some w1321, some w424, some w9327, some w16, some w445, none, none,
  none, none, some w73, some w22, some w2021, some w502, some w162, some w365, none, none, none, none,
  none, some w87, some w21, some w871, some w5031, some w4388, none, none, none, none, none, none,
  some w321, some w28154, none, none, none, none, none, none, none, none, none, some w376,
  some w28857, none, none, none, none, none, none, none, none, none, some w509, some w29484,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829
]
private def group27_pathWords17 : PathTable 10 := ⟨#[
  0, 156355896625, 251665994785, 302671090465, 362514326305, 444690813985, 517983265825, 0, 654819304225,
  728120972065, 0, 0, 0, 302671090450, 362514326290, 0, 0, 0,
  654819304210, 728120972050, 0, 0, 0, 0, 389104943635, 444690940435, 517985419795,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690936100,
  0, 0, 654820651300, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 654819070885, 728120959285, 0, 0, 0, 0,
  0, 0, 517985210950, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591181980775, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662818670200, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 709494073225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27793183521, 32373953569, 36344013601,
  40926204705, 45507564321, 0, 0, 15729124674, 18916942610, 23211909906, 27793183506, 32373954114,
  36344013586, 40926204690, 45507564306, 0, 0, 0, 0, 24319058979, 27793183779,
  32374080019, 36949082643, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 32374075684, 36345360676, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650213, 40926191925, 45507559989, 0, 0, 0,
  0, 0, 0, 32373936710, 36948873798, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41426166887, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 44343379576,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370
]⟩

private def group27_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001070609175, group27_pathWords17, 3, [1, 4]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group27_pathWords17.checked 19001070609175 = true from checked_of_cells (cells := group27_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w632, some w1, some w241, some w137, some w231, some w31165, none, some w4423, some w11, none, none,
  none, some w240, some w136, none, some w31164, none, some w4422, none, none, none, none, none,
  some w5605, some w63, some w5895, none, none, some w0, none, none, none, none, some w125, none,
  some w145, none, some w122, none, none, none, none, none, none, some w4, some w211, none,
  some w5906, some w18, none, none, none, none, none, none, some w225, none, none, none,
  none, none, none, none, none, none, none, some w331, none, none, none, none,
  none, none, none, none, none, none, some w567, none, none, none, none, none,
  none, none, none, none, none, some w909, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w2492, some w987, some w3161, some w28165,
  some w353, some w41, none, none, some w17, some w359, some w2491, none, some w3160, some w28164, some w363, none,
  none, none, none, none, some w10134, some w1321, some w424, some w9327, some w16, some w445, none, none,
  none, none, some w4772, some w22, some w7359, some w3845, some w1325, some w165, none, none, none, none,
  none, some w87, some w21, some w871, some w160, some w475, none, none, none, none, none, none,
  some w5008, some w3406, none, none, none, none, none, none, none, none, none, some w5022,
  some w3168, none, none, none, none, none, none, none, none, none, some w5038, some w2990,
  none, none, none, none, none, none, none, none, none, some w5293, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w14534, none, none, none, some w24892, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4121
]
private def group27_pathWords18 : PathTable 10 := ⟨#[
  0, 156138763825, 251665994785, 299196965665, 362514326305, 444690940465, 517985297185, 0, 654819304225,
  728121033265, 0, 0, 0, 299196965650, 362514326290, 0, 517985297170, 0,
  654819304210, 0, 0, 0, 0, 0, 389104943635, 444690940435, 517985419795,
  0, 0, 728121033235, 0, 0, 0, 0, 389104939300, 0,
  517985415460, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 654819070885, 728120889925, 0, 0, 0, 0,
  0, 0, 517985280310, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591183090535, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662836426360, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 709778171785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 24319058721, 27793183777, 32374088481, 36948960033,
  40926290721, 45507564577, 0, 0, 15729124674, 18916942610, 24319058706, 0, 32374088466,
  36948960018, 40926290706, 0, 0, 0, 0, 0, 24319058979, 27793183779,
  32374080019, 36949082643, 40926265875, 45507559955, 0, 0, 0, 0, 24319058724,
  27793174820, 32374088484, 36949078308, 40926290724, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650213, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32374080054, 36948943158, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36948943719, 41427276647, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41427285624, 44361135736,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44361279369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1519941169, 0, 0,
  0, 2589221665, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557882949
]⟩

private def group27_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001070613015, group27_pathWords18, 3, [0, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group27_pathWords18.checked 19001070613015 = true from checked_of_cells (cells := group27_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w231, none, none, some w1253, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w310,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, some w97, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w3822, some w14, some w987, some w1466, some w8558,
  some w353, some w41, none, none, some w17, some w51, some w15, none, none, none, some w363, none,
  none, none, none, some w2286, some w2667, some w2749, some w424, some w2760, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w502, some w1325, none, none, none, none, none,
  none, some w146, some w21, some w284, some w6149, none, none, none, none, none, none, none,
  some w159, some w23, some w5027, none, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6839,
  some w11079, some w149, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w12507, some w472, none, none, none, none,
  none, none, none, none, none, some w1787
]
private def group27_pathWords19 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690940465, 0, 0, 654817122865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 299196965395, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 591146415700, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18699810337, 23211909921, 27793183777, 32374080049, 36949094961,
  40926290721, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 40926290706, 0, 0, 0, 0, 18699809299, 24319058451, 27793183251,
  32374080019, 36949094931, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36345360676, 40926290724, 0, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946650981, 40926057381, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40921807446, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1168738081, 1519941153, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1519941156, 1737073444, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073445
]⟩

private def group27_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001070668439, group27_pathWords19, 3, [0, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group27_pathWords19.checked 19001070668439 = true from checked_of_cells (cells := group27_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, none, none, some w1253, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w310,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w852,
  some w72, some w97, some w122, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w8468, some w8469, some w3822, some w14, some w1601, some w281, some w1575,
  some w353, some w141, none, none, some w17, some w51, some w15, some w1600, none, none, some w363, some w142,
  none, none, none, some w2286, some w2667, some w2886, some w424, some w2760, some w16, some w92, none, none,
  none, none, some w73, some w22, some w2021, some w502, some w162, some w365, none, none, none, none,
  none, some w87, some w21, some w284, some w6149, some w919, none, none, none, none, none, none,
  some w8525, some w23, some w5027, some w1195, none, none, none, none, none, none, none, some w8557,
  some w35, none, none, none, none, none, none, none, none, none, some w8589, some w37,
  none, none, none, none, none, none, none, none, none, some w8613, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6839,
  none, none, none, none, none, some w1815, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w14852
]
private def group27_pathWords20 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 0, 0, 654817122865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 299196965395, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690936100,
  517982987860, 591146415700, 654820651300, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10327008561, 14404843041, 18699810337, 23211909921, 27793183521, 32373953569, 36946929441,
  40926290721, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793183506, 0,
  0, 40926290706, 45507564306, 0, 0, 0, 18699809299, 24319058451, 27289743891,
  32374080019, 36949094931, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32374075684, 36345360676, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 40926057381, 45507551541, 0, 0, 0,
  0, 0, 0, 32374075686, 36946650198, 40921807446, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36948873831, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41426167416, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44343388041, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1168738081, 0, 0, 0,
  0, 0, 2844222001, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844205908
]⟩

private def group27_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001070668567, group27_pathWords20, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group27_pathWords20.checked 19001070668567 = true from checked_of_cells (cells := group27_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w1452, some w4628, some w3, some w137, some w30524, none, some w19705, some w4423, some w5635, none, none,
  none, some w2, some w136, none, none, none, some w4422, none, none, none, none, some w19364,
  none, some w30523, none, some w19704, none, some w4664, none, none, none, none, some w10380, some w109,
  some w1699, some w97, some w31893, none, none, none, none, none, none, none, none, some w1176,
  none, none, none, none, none, none, none, none, some w1454, none, some w19754, none,
  none, none, none, none, none, none, none, some w1529, none, none, none, none,
  none, none, none, none, none, none, some w1512, none, none, none, none, none,
  none, none, none, none, none, some w1532, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w340, some w14, some w26650, none, some w7907,
  some w353, some w8645, none, none, some w11257, some w359, some w15, none, none, some w8532, some w363, none,
  none, none, none, some w2286, none, some w2749, none, some w2760, some w7944, some w176, none, none,
  none, none, some w11287, some w9240, some w352, some w407, some w343, none, none, none, none, none,
  none, some w146, none, some w2677, some w2545, none, none, none, none, none, none, none,
  some w12946, some w2759, some w28551, none, none, none, none, none, none, none, none, some w13036,
  some w2896, none, none, none, none, none, none, none, none, none, some w15334, some w3292,
  none, none, none, none, none, none, none, none, none, some w15397, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6839,
  none, none, none, some w2659, some w14698, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2661, some w5223, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w5500
]
private def group27_pathWords21 : PathTable 10 := ⟨#[
  0, 160096098865, 251665990945, 298089816865, 362514326305, 431016669745, 0, 591183376945, 654819304225,
  728120971825, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  654819304210, 0, 0, 0, 0, 302671090195, 0, 431016669715, 0,
  591183376915, 0, 728120971795, 0, 0, 0, 0, 352517195620, 444690797140,
  517982987620, 591146415700, 654748919140, 0, 0, 0, 0, 0, 0,
  0, 0, 591146415685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987590, 0, 654748919110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146407015, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249490040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700387190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18916942625, 23211909921, 26938541857, 0, 36344013601,
  40926290721, 45507560737, 0, 0, 15729124434, 18916942610, 23211909906, 0, 0,
  36344013586, 40926290706, 0, 0, 0, 0, 18699809299, 0, 27793183251,
  0, 36949094931, 40926204435, 45507564051, 0, 0, 0, 0, 22073149284,
  27793175124, 32373936724, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793174821, 0, 36946736709, 41390601797, 0, 0, 0, 0,
  0, 0, 0, 32373941574, 36946650438, 40921965894, 0, 0, 0,
  0, 0, 0, 0, 0, 36946728039, 41390593127, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391834744, 43774199416,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43794065289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1168738081, 0, 0, 0,
  2271585057, 2557887777, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2309165652, 2586998356, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586990200
]⟩

private def group27_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001070674567, group27_pathWords21, 3, [0, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group27_pathWords21.checked 19001070674567 = true from checked_of_cells (cells := group27_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w231, some w9443, some w19705, some w4423, some w11, none, none,
  none, some w2, some w136, none, none, none, some w4422, none, none, none, none, some w30238,
  some w5605, some w63, some w5895, some w19704, none, some w0, none, none, none, none, some w7, none,
  none, some w97, some w122, none, none, none, none, none, none, some w4, some w211, some w1176,
  some w5906, none, none, none, none, none, none, none, some w5, none, some w19754, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w340, some w14, none, none, none,
  some w353, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w73, none, none, none, some w1325, none, none, none, none, none,
  none, none, none, none, some w2545, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6839,
  some w23788, none, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w23785, none, none, none, some w5223, none,
  none, none, none, none, none, none, none, none, some w11164
]
private def group27_pathWords22 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 444690940465, 517985419825, 591183376945, 654819304225,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  654819304210, 0, 0, 0, 0, 302167650835, 389104943635, 444690940435, 517985419795,
  591183376915, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146415685, 654819070885, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654748919110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18916942625, 23211909921, 0, 0, 0,
  40926290721, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909924,
  0, 0, 0, 40926290724, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 41390601797, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1168738081, 1519940145, 0, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1513170788, 0, 0, 0, 2586998356, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2586998341
]⟩

private def group27_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001070674455, group27_pathWords22, 2, [0, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group27_pathWords22.checked 19001070674455 = true from checked_of_cells (cells := group27_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells23 : List (Option (WordWitness 10)) := [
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
  none, none, none, none, none, none, none, none, none, none, none, some w6839,
  none, some w149, none, some w2659, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, some w3808, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2658
]
private def group27_pathWords23 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 0, 1168738081, 0, 1737073441, 0,
  2271585057, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 2271585060, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2266178646
]⟩

private def group27_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001070699031, group27_pathWords23, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group27_pathWords23.checked 19001070699031 = true from checked_of_cells (cells := group27_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells24 : List (Option (WordWitness 10)) := [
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
  none, some w149, none, some w2659, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, some w3808, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2143
]
private def group27_pathWords24 : PathTable 10 := ⟨#[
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
  2271585057, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 2271585060, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309165654
]⟩

private def group27_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001070731927, group27_pathWords24, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group27_pathWords24.checked 19001070731927 = true from checked_of_cells (cells := group27_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells25 : List (Option (WordWitness 10)) := [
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
  none, none, none, none, none, none, none, none, none, some w17273, none, some w312,
  none, some w4314, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w23854, none, some w14667, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3261
]
private def group27_pathWords25 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 0, 0, 1168738098, 0, 1737073426,
  0, 2271585042, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1705210388, 0, 2309190164, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268206166
]⟩

private def group27_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001070797327, group27_pathWords25, 3, [1, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group27_pathWords25.checked 19001070797327 = true from checked_of_cells (cells := group27_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1362, some w84, some w9443, some w2699, some w4423, some w11, none, none,
  none, some w2, some w1361, some w83, none, none, some w4422, none, none, none, none, none,
  some w5605, some w63, some w5895, some w572, none, some w0, none, none, none, none, some w7, none,
  none, none, some w122, none, none, none, none, none, none, some w4, some w211, some w127,
  some w5906, none, none, none, none, none, none, none, some w5, none, some w2095, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, none, none, some w202, none, none, none,
  some w4805, none, none, none, none, none, some w203, none, none, none, some w5029, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w896, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23332, none, none,
  some w23789, none, none, none, some w193, none, none, none, none, none, some w2380, none,
  none, none, some w24715, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w7279
]
private def group27_pathWords26 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370567389985, 434991899425, 517985419825, 591185527345, 654819304225,
  728121033265, 0, 0, 0, 298089816850, 370567389970, 434991899410, 0, 0,
  654819304210, 0, 0, 0, 0, 0, 389104943635, 444690940435, 517985419795,
  591185527315, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146403685, 654819070885, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654783363670, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 0, 0, 22675039009, 0, 0, 0,
  40924193569, 0, 0, 0, 0, 0, 22675038994, 0, 0,
  0, 40924193554, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 41390589797, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 611736113, 0, 0, 1519940641, 0, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 1417189938, 0,
  0, 0, 2557762098, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2586911845
]⟩

private def group27_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001070871063, group27_pathWords26, 2, [0, 1, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group27_pathWords26.checked 19001070871063 = true from checked_of_cells (cells := group27_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w658, some w1, some w3, some w1207, some w84, none, some w2699, some w1253, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, some w437,
  none, some w63, none, some w572, none, some w0, none, none, none, none, some w7, none,
  some w72, some w97, some w122, none, none, none, none, none, none, some w4, none, some w252,
  none, none, none, none, none, none, none, none, some w5, some w905, some w1290, none,
  none, none, none, none, none, none, none, some w186, none, none, none, none,
  none, none, none, none, none, none, some w429, none, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w26255, some w202, some w987, some w1466, some w8559,
  some w4805, some w41, none, none, some w17, some w51, some w203, some w692, none, none, some w5029, none,
  none, none, none, some w2286, some w6104, some w2886, some w424, some w15239, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w502, some w1325, none, none, none, none, none,
  none, some w87, some w21, some w1692, some w3679, none, none, none, none, none, none, none,
  some w96, some w27683, some w28581, none, none, none, none, none, none, none, none, some w2502,
  some w2024, none, none, none, none, none, none, none, none, none, some w2546, some w1769,
  none, none, none, none, none, none, none, none, none, some w2300, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w9112, none, some w9131, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w24271, some w612, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1867
]
private def group27_pathWords27 : PathTable 10 := ⟨#[
  0, 164625947185, 251665994785, 298089816865, 369979071025, 434991899425, 0, 591185527345, 654817122865,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 307251995155, 0, 444690940435, 0,
  591185527315, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146411845, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146415190, 654787096870, 0, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 19203249697, 22675039009, 27793183777, 32374080049, 36949095457,
  40924193569, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  0, 40924193554, 0, 0, 0, 0, 18699809299, 24319050259, 27289743891,
  32374080019, 36948963859, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36345360676, 40926290724, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650949, 41390597957, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36311806246, 40924193574, 0, 0, 0,
  0, 0, 0, 0, 0, 36946732359, 41390597447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391903864, 43774268536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43795171209, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1732616993, 0,
  2269487905, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2269487910, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911864
]⟩

private def group27_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001070930455, group27_pathWords27, 3, [0, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group27_pathWords27.checked 19001070930455 = true from checked_of_cells (cells := group27_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w120, none, none, some w423, some w13, none, none,
  none, some w2, none, some w119, none, none, none, some w12, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, some w122, some w1113, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w1260, some w5828,
  some w80, some w973, none, none, some w17, some w273, some w15, some w303, some w1259, none, some w85, some w993,
  none, none, none, some w522, none, some w2749, some w424, none, some w16, some w333, none, none,
  none, none, some w432, some w22, some w18510, some w502, some w4367, some w6970, none, none, none, none,
  none, some w146, some w21, none, none, none, none, none, none, none, none, none,
  some w159, some w23, some w1250, none, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2485,
  none, some w149, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7260
]
private def group27_pathWords28 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690940705, 0, 0, 654820652065,
  728121033505, 0, 0, 0, 298089816850, 0, 444690940690, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 654820651300, 728121024820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 32374080289, 36345361441,
  40926266145, 45507494689, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 32374080274,
  0, 40926266130, 45507494674, 0, 0, 0, 17807411619, 0, 27793183251,
  32374080019, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 32374071604, 36345360676, 40925540644, 45507486004, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390589302, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1165531697, 0, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1733964068
]⟩

private def group27_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001071125175, group27_pathWords28, 3, [0, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group27_pathWords28.checked 19001071125175 = true from checked_of_cells (cells := group27_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w100, none, none, some w3720, some w11, none, none,
  some w26, some w2, some w285, some w477, none, none, some w3719, some w50, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w27, some w4637,
  none, none, some w550, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w1601, some w281, some w9291,
  some w353, some w141, none, none, some w1477, some w273, some w15, some w1600, some w851, some w8538, some w363, some w142,
  none, none, none, none, none, some w1354, some w424, none, some w16, some w333, none, none,
  none, none, some w1582, some w82, some w9278, some w997, some w684, some w8642, none, none, none, none,
  none, some w239, some w86, none, none, none, none, none, none, none, none, none,
  some w232, some w90, some w3166, none, none, none, none, none, none, none, none, some w1552,
  some w113, none, none, none, none, none, none, none, none, none, some w1745, some w114,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2242, none, none,
  none, none, some w1615, some w7838, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14693, some w12743,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6074
]
private def group27_pathWords29 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690813985, 0, 0, 654820651585,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 444690813970, 0, 0,
  654820651330, 728121033010, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 444690936340,
  0, 0, 654820651540, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27793183521, 32373953569, 36345360961,
  40926290721, 45507564321, 0, 0, 15729120274, 18648507154, 23211909906, 27793183506, 32373953554,
  36345360706, 40926290706, 45507564306, 0, 0, 0, 0, 0, 27793183763,
  32374080019, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207764,
  27793175060, 32374075924, 36345360916, 40926261780, 45507490324, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41391572342, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1165531698, 0, 0,
  0, 0, 2557891346, 2844218130, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557817364, 2844218132, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736019337
]⟩

private def group27_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001071125279, group27_pathWords29, 3, [1, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group27_pathWords29.checked 19001071125279 = true from checked_of_cells (cells := group27_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w120, none, none, some w423, some w13, none, none,
  none, some w2, none, some w119, none, none, none, some w12, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w852,
  none, none, some w122, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w1601, some w1260, some w5828,
  some w80, some w973, none, none, some w17, some w273, some w15, some w1600, some w1259, none, some w85, some w993,
  none, none, none, none, none, some w1321, some w424, none, some w16, some w333, none, none,
  none, none, some w432, some w22, some w2021, some w502, some w162, some w1626, none, none, none, none,
  none, some w87, some w21, none, none, none, none, none, none, none, none, none,
  some w96, some w23, some w1250, none, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2485,
  none, none, none, none, some w2738, some w2114, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w9150, some w3819,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4125
]
private def group27_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690940705, 0, 0, 654820652065,
  728121033505, 0, 0, 0, 298089816850, 0, 444690940690, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690936100,
  0, 0, 654820651300, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27793183521, 32374080289, 36345361441,
  40926266145, 45507494689, 0, 0, 15729124674, 18648507154, 23211909906, 27793183506, 32374080274,
  0, 40926266130, 45507494674, 0, 0, 0, 0, 0, 27793183779,
  32374080019, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 32374075684, 36345360676, 40926261540, 45507490084, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390589302, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1165531697, 0, 0, 0,
  0, 2557821729, 2844218145, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557817124, 2844218148, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067913
]⟩

private def group27_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001071125303, group27_pathWords30, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group27_pathWords30.checked 19001071125303 = true from checked_of_cells (cells := group27_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w2352, some w1, some w1798, some w137, some w2033, some w9443, some w31719, some w4423, some w11, none, none,
  none, some w1797, some w136, some w2032, none, none, some w4422, none, none, none, none, none,
  some w5605, some w63, some w5895, some w31718, none, some w0, none, none, none, none, some w7, some w155,
  none, none, some w122, none, none, none, none, none, none, some w4, some w211, some w2913,
  some w5906, none, none, none, none, none, none, none, some w5, some w185, some w31924, none,
  none, none, none, none, none, none, none, some w2457, none, none, none, none,
  none, none, none, none, none, none, some w2563, none, none, none, none, none,
  none, none, none, none, none, some w2567, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w302, none, some w7907,
  some w353, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w27713, some w28595, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w355, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w2659, some w10038, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w4974, some w612, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w5499
]
private def group27_pathWords31 : PathTable 10 := ⟨#[
  0, 156321225265, 251665994785, 302116348705, 362514326305, 430965367585, 517985419825, 591186510385, 654819304225,
  728121033265, 0, 0, 0, 302116348690, 362514326290, 430965367570, 0, 0,
  654819304210, 0, 0, 0, 0, 0, 389104943635, 444690940435, 517985419795,
  591186510355, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146403445, 654819070885, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 654808650310, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403415, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249432440, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386269065,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 27238441761, 0, 36344013601,
  40926290721, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36333359686, 40925540934, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2271585057, 2557846305, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309165638, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586985848
]⟩

private def group27_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001071133207, group27_pathWords31, 2, [0, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group27_pathWords31.checked 19001071133207 = true from checked_of_cells (cells := group27_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w852,
  none, some w97, some w122, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w1601, some w281, some w1575,
  some w353, some w141, none, none, some w17, some w273, some w15, some w1600, none, none, some w363, some w142,
  none, none, none, some w2286, none, some w2886, some w424, some w2760, some w16, some w333, none, none,
  none, none, some w432, some w22, some w2021, some w502, some w162, some w1626, none, none, none, none,
  none, some w87, some w21, some w284, none, none, none, none, none, none, none, none,
  some w96, some w23, some w5027, some w1195, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6839,
  none, some w149, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7260
]
private def group27_pathWords32 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690936100,
  0, 591146415700, 654820651300, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27793183521, 32373953569, 36946929441,
  40926290721, 45507564321, 0, 0, 15729124674, 18648507154, 23211909906, 27793183506, 0,
  0, 40926290706, 45507564306, 0, 0, 0, 18699809299, 0, 27289743891,
  32374080019, 36949094931, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 32374075684, 36345360676, 40926261540, 45507490084, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40921807446, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1168738081, 0, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1733964068
]⟩

private def group27_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001071190807, group27_pathWords32, 3, [0, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group27_pathWords32.checked 19001071190807 = true from checked_of_cells (cells := group27_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w120, some w627, none, some w423, some w13, none, none,
  none, some w2, none, some w119, none, none, none, some w12, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w852,
  some w1954, none, some w122, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w1045, none,
  none, none, none, none, none, none, none, some w6, none, some w325, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w26151, some w14, some w1601, some w1260, some w5828,
  some w80, some w141, none, none, some w17, some w51, some w15, some w1600, some w1259, none, some w85, some w142,
  none, none, none, none, none, some w1321, some w424, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w2021, some w502, some w162, some w365, none, none, none, none,
  none, some w87, some w21, none, some w282, none, none, none, none, none, none, none,
  some w96, some w23, some w10306, some w1356, none, none, none, none, none, none, none, some w115,
  some w35, some w1389, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7763,
  none, none, none, none, some w772, some w3963, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2432, some w5787,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w14787
]
private def group27_pathWords33 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690940705, 508219267105, 0, 654820652065,
  728121033505, 0, 0, 0, 298089816850, 0, 444690940690, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690936100,
  508326060340, 0, 654820651300, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662837471350, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18158614561, 23211909921, 27793183521, 32374080289, 36345361441,
  40926266145, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793183506, 32374080274,
  0, 40926266130, 45507564306, 0, 0, 0, 0, 0, 27793183779,
  32374080019, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32374075684, 36345360676, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41426167926, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1129740321, 0, 0, 0,
  0, 2557891361, 2740353057, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891364, 2740353060, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2772636297
]⟩

private def group27_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001074795319, group27_pathWords33, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group27_pathWords33.checked 19001074795319 = true from checked_of_cells (cells := group27_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w231, some w143, none, some w1253, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w310,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, none, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w3822, some w14, some w987, some w1466, some w7902,
  some w353, some w41, none, none, some w17, some w51, some w15, none, none, none, some w363, none,
  none, none, none, some w4564, some w2667, some w2749, some w424, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w502, some w1325, some w326, none, none, none, none,
  none, some w146, some w21, none, some w282, none, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, some w149, some w10010, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, some w3807, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2326
]
private def group27_pathWords34 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690940465, 508218087985, 0, 654817122865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 299196965395, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18699810337, 23211909921, 27793183777, 32374080049, 36341832241,
  40926290721, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 40926290706, 0, 0, 0, 0, 18699810339, 24319058451, 27793183251,
  32374080019, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36345360676, 40926290724, 43774408276, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 1737073441, 2023380001,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 1985622308, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371046
]⟩

private def group27_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001074797207, group27_pathWords34, 3, [0, 3, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group27_pathWords34.checked 19001074797207 = true from checked_of_cells (cells := group27_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, some w143, none, some w1253, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w310,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w852,
  some w72, none, some w122, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w8468, some w8469, some w3822, some w14, some w1601, some w281, some w7902,
  some w353, some w141, none, none, some w17, some w51, some w15, some w1600, none, none, some w363, some w142,
  none, none, none, some w4564, some w2667, some w1321, some w424, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w2021, some w502, some w162, some w365, none, none, none, none,
  none, some w87, some w21, none, some w282, some w919, none, none, none, none, none, none,
  some w8525, some w23, some w10306, none, none, none, none, none, none, none, none, some w8557,
  some w35, some w1389, none, none, none, none, none, none, none, none, some w8589, some w37,
  none, none, none, none, none, none, none, none, none, some w8613, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4115,
  none, none, none, none, none, some w3963, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w5787
]
private def group27_pathWords35 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 508218087985, 0, 654817122865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 299196965395, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690936100,
  517982987860, 0, 654820651300, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10327008561, 14404843041, 18699810337, 23211909921, 27793183521, 32373953569, 36341832241,
  40926290721, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793183506, 0,
  0, 40926290706, 45507564306, 0, 0, 0, 18699810339, 24319058451, 27793183779,
  32374080019, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32374075684, 36345360676, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41390606181, 45507551541, 0, 0, 0,
  0, 0, 0, 32374075686, 36946650198, 41426167926, 0, 0, 0,
  0, 0, 0, 0, 0, 36948873831, 41390589287, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 41426167416, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44343388041, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1161467937, 0, 0, 0,
  0, 0, 2740353057, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2740353060
]⟩

private def group27_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001074797335, group27_pathWords35, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group27_pathWords35.checked 19001074797335 = true from checked_of_cells (cells := group27_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w632, some w1, some w241, none, some w231, some w59, none, some w1380, some w11, none, none,
  none, some w240, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w125, some w109,
  some w145, none, some w122, some w801, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w225, none, none, none,
  none, none, none, none, none, none, none, some w331, none, none, none, none,
  none, none, none, none, none, none, some w567, none, none, none, none, none,
  none, none, none, none, none, some w909, none, none, none, none, none, none,
  none, none, none, none, none, some w12756, some w213, some w14931, some w2492, some w987, some w3161, some w188,
  some w353, some w41, none, none, some w17, some w3823, some w2491, none, some w3160, none, some w363, none,
  none, none, none, some w12779, none, some w2749, some w424, none, some w16, some w176, none, none,
  none, none, some w4772, some w22, some w7359, some w3845, some w1325, some w165, none, none, none, none,
  none, some w146, some w21, none, some w160, some w897, none, none, none, none, none, none,
  some w12947, some w3406, none, none, none, none, none, none, none, none, none, some w13046,
  some w3168, none, none, none, none, none, none, none, none, none, some w11532, some w2990,
  none, none, none, none, none, none, none, none, none, some w13198, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, none, none, none, some w2017, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6416, some w1051,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17833
]
private def group27_pathWords36 : PathTable 10 := ⟨#[
  0, 156138763825, 251665994785, 299196965665, 0, 444690940465, 517983327265, 0, 654818563105,
  728121033265, 0, 0, 0, 299196965650, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 389104939300, 444690797140,
  517985415460, 0, 654820651300, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517985280310, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591183090535, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662836426360, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 709778171785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10109875761, 15729124641, 18693388321, 24319058721, 27793183777, 32374088481, 36946990113,
  40926290721, 45507564577, 0, 0, 15729124674, 18699810354, 24319058706, 0, 32374088466,
  0, 40926290706, 0, 0, 0, 0, 17811736419, 0, 27793183251,
  32374080019, 0, 40926265875, 45507564051, 0, 0, 0, 0, 24319058724,
  27793174820, 32374088484, 36949078308, 40926290724, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32374071606, 36948943158, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36948808551, 41427276647, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41425122936, 44361135736,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44326676361, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 0, 0,
  0, 2587251745, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2589339940, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2774733449
]⟩

private def group27_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001074799255, group27_pathWords36, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group27_pathWords36.checked 19001074799255 = true from checked_of_cells (cells := group27_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w632, some w1, some w241, none, some w100, some w59, none, some w1380, some w542, none, none,
  none, some w240, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w125, some w852,
  some w145, none, some w122, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w225, none, none, none,
  none, none, none, none, none, none, none, some w331, none, none, none, none,
  none, none, none, none, none, none, some w567, none, none, none, none, none,
  none, none, none, none, none, some w909, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14931, some w2492, some w1601, some w3161, some w188,
  some w353, some w141, none, none, some w17, some w3823, some w2491, some w1600, some w3160, none, some w363, some w142,
  none, none, none, none, none, some w1321, some w424, none, some w16, some w92, none, none,
  none, none, some w4772, some w22, some w2021, some w3845, some w162, some w165, none, none, none, none,
  none, some w87, some w21, none, some w160, some w475, none, none, none, none, none, none,
  some w5008, some w3406, some w10306, none, none, none, none, none, none, none, none, some w5022,
  some w3168, some w7429, none, none, none, none, none, none, none, none, some w5038, some w2990,
  none, none, none, none, none, none, none, none, none, some w5293, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7765,
  none, none, none, none, some w772, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6416, some w1051,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17833
]
private def group27_pathWords37 : PathTable 10 := ⟨#[
  0, 156138763825, 251665994785, 299196965665, 0, 444690813985, 517983327265, 0, 654818563105,
  728120906785, 0, 0, 0, 299196965650, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 389104939300, 444690936100,
  517985415460, 0, 654820651300, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517985280310, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591183090535, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662836426360, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 709778171785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18693388321, 24319058721, 27793183521, 32374088481, 36946990113,
  40926290721, 45507564321, 0, 0, 15729124674, 18699810354, 24319058706, 27793183506, 32374088466,
  0, 40926290706, 45507564306, 0, 0, 0, 0, 0, 27793183779,
  32374080019, 0, 40926265875, 45507564579, 0, 0, 0, 0, 24319058724,
  27793174820, 32374075684, 36949078308, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32374080054, 36948943158, 41426167926, 0, 0, 0,
  0, 0, 0, 0, 0, 36948943719, 41427276647, 45502190439, 0,
  0, 0, 0, 0, 0, 0, 0, 41427285624, 44361135736,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44361279369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1161197601, 0, 0, 0,
  0, 2557891361, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2589339940, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2774733449
]⟩

private def group27_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001074799383, group27_pathWords37, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group27_pathWords37.checked 19001074799383 = true from checked_of_cells (cells := group27_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells38 : List (Option (WordWitness 10)) := [
  none, none, none, some w3, some w13314, some w120, some w13355, none, some w4423, some w13, none, none,
  none, some w2, some w13313, some w119, some w13354, none, some w4422, some w12, none, none, none, none,
  none, none, some w19539, none, some w15699, none, none, none, none, none, none, none,
  some w1954, none, some w1778, none, none, none, none, none, none, none, some w30883, none,
  some w1101, none, none, none, none, none, none, none, none, none, some w1045, none,
  none, none, none, none, none, none, none, none, some w15663, some w325, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w25861, some w26053, some w340, some w14, some w2668, some w1260, some w13050,
  some w80, some w1275, none, none, none, some w359, some w15, some w4779, some w1259, some w13049, some w85, some w1349,
  none, none, none, some w18129, none, some w26649, some w6916, none, some w7961, some w29502, none, none,
  none, none, some w26580, some w18307, some w18448, none, some w19003, some w19157, none, none, none, none,
  none, some w26636, some w27177, none, some w2547, some w2126, none, none, none, none, none, none,
  some w27291, none, some w28456, some w1356, none, none, none, none, none, none, none, some w27523,
  some w18850, some w9401, none, none, none, none, none, none, none, none, some w28872, none,
  none, none, none, none, none, none, none, none, none, some w29511, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, none,
  some w17412, none, some w14723, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w24082, none, some w24640, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w24641
]
private def group27_pathWords38 : PathTable 10 := ⟨#[
  0, 0, 0, 298089816865, 389104943905, 444690940705, 517985420065, 0, 654819304225,
  728121033505, 0, 0, 0, 298089816850, 389104943890, 444690940690, 517985420050, 0,
  654819304210, 728121033490, 0, 0, 0, 0, 0, 0, 507974877715,
  0, 662841033235, 0, 0, 0, 0, 0, 0, 0,
  508326060340, 0, 662875676980, 0, 0, 0, 0, 0, 0,
  0, 507931429285, 0, 662249698885, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 662837471350, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 653392499815, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10899252273, 15657760801, 18916942625, 23211909921, 27182929953, 32374080289, 36949082913,
  40926266145, 45507560225, 0, 0, 0, 18916942610, 23211909906, 27793183794, 32374080274,
  36949082898, 40926266130, 45507560210, 0, 0, 0, 18885476883, 0, 26938540563,
  31770378771, 0, 41429729811, 44365742611, 0, 0, 0, 0, 24210736996,
  27289723188, 31770378804, 0, 41429729844, 44400386356, 0, 0, 0, 0,
  0, 26895092133, 31745804709, 0, 41392043589, 43774408261, 0, 0, 0,
  0, 0, 0, 32247096646, 0, 40837031238, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 34917209191, 40839566439, 45501985895, 0,
  0, 0, 0, 0, 0, 0, 0, 41429512488, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44396909193, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 0,
  1984275218, 0, 2589344530, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2015442021, 0, 2552312933, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552312935
]⟩

private def group27_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001074803239, group27_pathWords38, 3, [1, 4, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group27_pathWords38.checked 19001074803239 = true from checked_of_cells (cells := group27_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w1452, some w4628, some w3, some w137, none, some w30891, none, some w4423, some w5635, none, none,
  none, some w2, some w136, none, none, none, some w4422, none, none, none, none, some w19364,
  none, none, some w19539, none, some w15699, some w4664, none, none, none, none, some w10380, some w109,
  some w1699, none, some w62, none, none, none, none, none, none, none, none, none,
  some w1101, none, none, none, none, none, none, none, some w1454, none, none, none,
  none, none, none, none, none, none, none, some w1529, some w15663, none, none, none,
  none, none, none, none, none, none, some w1512, none, none, none, none, none,
  none, none, none, none, none, some w1532, none, none, none, none, none, none,
  none, none, none, none, none, none, some w213, some w340, none, none, some w27181, none,
  some w353, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w18129, none, none, some w6916, none, some w7944, none, none, none,
  none, none, none, none, some w352, none, some w584, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2896, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14464, some w23578,
  none, none, some w12534, none, some w14698, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w5764, none, none, some w17477, none,
  some w6410, none, none, none, none, none, none, none, some w12555, none, some w17642, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w24809
]
private def group27_pathWords39 : PathTable 10 := ⟨#[
  0, 160096098865, 251665990945, 298089816865, 362514326305, 0, 507974877745, 0, 654819304225,
  728120971825, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  654819304210, 0, 0, 0, 0, 302671090195, 0, 0, 507974877715,
  0, 662841033235, 728120971795, 0, 0, 0, 0, 352517195620, 444690797140,
  517982987620, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 662249698885, 0, 0, 0, 0, 0,
  0, 0, 517982987590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146407015, 653392499815, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249490040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700387190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124641, 18916942625, 0, 0, 31748429857, 0,
  40926290721, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 18885476883, 0, 0,
  31770378771, 0, 40926204435, 0, 0, 0, 0, 0, 0,
  0, 32373936724, 0, 41392043604, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41390593127, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 978745377, 1180342305, 0, 0, 1984275233,
  0, 2557887777, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164411411, 0,
  0, 2023379475, 0, 2557891091, 0, 0, 0, 0, 0,
  0, 0, 2023371348, 0, 2552314452, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586989671
]⟩

private def group27_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001074803335, group27_pathWords39, 2, [0, 2, 3, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group27_pathWords39.checked 19001074803335 = true from checked_of_cells (cells := group27_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w231, some w9443, none, some w4423, some w11, none, none,
  none, some w2, some w136, none, none, none, some w4422, none, none, none, none, none,
  some w5605, some w63, some w5895, none, some w15699, some w0, none, none, none, none, some w7, none,
  none, none, some w122, none, none, none, none, none, none, some w4, some w211, none,
  some w1101, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w15663, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w599, none, some w14, none, some w12951, none,
  some w353, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w10134, none, some w424, none, some w16, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w21, none, some w2547, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w18850, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14464, none,
  some w5766, none, some w12534, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w12484, none, some w11116, none,
  some w24898, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1139, none, some w7279, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w3959
]
private def group27_pathWords40 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 444690940465, 517985419825, 0, 654819304225,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  654819304210, 0, 0, 0, 0, 0, 389104943635, 444690940435, 517985419795,
  0, 662841033235, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 662249698885, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 653392499815, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124385, 0, 23211909921, 0, 32374088737, 0,
  40926290721, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 24319058979, 0,
  32374080019, 0, 40926265875, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373936709, 0, 41392043589, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40839566439, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 978745377, 0, 1416069681, 0, 1984275233,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1416069651,
  0, 2023380003, 0, 2589344275, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333, 0, 2586911845, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586911847
]⟩

private def group27_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001074803223, group27_pathWords40, 2, [0, 2, 4, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group27_pathWords40.checked 19001074803223 = true from checked_of_cells (cells := group27_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w930, some w84, some w143, some w2699, some w8056, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, some w1876,
  none, some w63, none, some w572, none, some w0, none, none, none, none, some w7, none,
  none, some w97, some w122, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w905, some w260, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w18142, some w202, some w987, some w1466, some w8559,
  some w4805, some w41, none, none, some w17, some w51, some w203, some w692, none, none, some w5029, none,
  none, none, none, some w2286, some w6104, some w2886, some w424, some w15239, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w502, some w1325, some w326, none, none, none, none,
  none, some w87, some w21, some w1692, some w1922, none, none, none, none, none, none, none,
  some w96, some w23, some w4611, some w3411, none, none, none, none, none, none, none, some w115,
  some w18847, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w9112, none, some w9131, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140, some w612, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24904
]
private def group27_pathWords41 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371316005425, 434991899425, 508218087985, 591185527345, 653446765105,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 306648285715, 0, 444690940435, 0,
  591185527315, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146415190, 662249698390, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 19165517857, 22675039009, 27793183777, 32374080049, 36949095457,
  40924193569, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  0, 40924193554, 0, 0, 0, 0, 18699809299, 24319050259, 27289743891,
  32374080019, 36948963859, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36345360676, 40926290724, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650949, 41390606149, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390601302, 43774407766, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40837031239, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1732616993, 0,
  2269487905, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2589357096
]⟩

private def group27_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001075122711, group27_pathWords41, 3, [0, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group27_pathWords41.checked 19001075122711 = true from checked_of_cells (cells := group27_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells42 : List (Option (WordWitness 10)) := [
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
  some w24090, none, none, some w11200, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w936
]
private def group27_pathWords42 : PathTable 10 := ⟨#[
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
  2017088530, 0, 0, 2775024402, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2736866663
]⟩

private def group27_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001078989343, group27_pathWords42, 3, [1, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group27_pathWords42.checked 19001078989343 = true from checked_of_cells (cells := group27_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w120, some w860, none, some w491, some w13, none, none,
  none, some w2, none, some w119, none, none, none, some w12, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w852,
  some w384, none, some w210, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w690, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w1601, some w1260, some w5828,
  some w80, some w141, none, none, some w17, some w51, some w15, some w1600, some w1259, none, some w85, some w142,
  none, none, none, none, none, some w1321, some w424, none, some w16, some w92, none, none,
  none, none, some w73, some w5252, some w2021, some w502, some w162, some w5586, none, none, none, none,
  none, some w87, some w21, none, none, none, none, none, none, none, none, none,
  some w96, some w23, some w7409, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w772, some w6077, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2432, some w11201,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6422
]
private def group27_pathWords43 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690940705, 508326065185, 0, 662875681825,
  728121033505, 0, 0, 0, 298089816850, 0, 444690940690, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690936100,
  508326064420, 0, 662875681060, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662836426870, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27793183521, 32374080289, 36345361441,
  40926266145, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793183506, 32374080274,
  0, 40926266130, 45507564306, 0, 0, 0, 0, 0, 27793183779,
  32374080019, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27289727268, 32374075684, 36345360676, 40926261540, 44400390436, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41427286134, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891361, 2775024417, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891364, 2775024420, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2772571017
]⟩

private def group27_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001078989623, group27_pathWords43, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group27_pathWords43.checked 19001078989623 = true from checked_of_cells (cells := group27_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, some w5066, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w310,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w852,
  some w384, none, some w210, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w690, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w8468, some w8469, some w26214, some w14, some w1601, some w4342, some w7902,
  some w4007, some w141, none, none, some w17, some w51, some w15, some w1600, some w4785, none, some w4819, some w142,
  none, none, none, some w4564, some w2667, some w1321, some w424, none, some w16, some w92, none, none,
  none, none, some w73, some w5252, some w2021, some w502, some w162, some w5586, none, none, none, none,
  none, some w87, some w21, none, some w1577, some w919, none, none, none, none, none, none,
  some w8525, some w23, some w7409, some w192, none, none, none, none, none, none, none, some w8557,
  some w28486, some w5298, none, none, none, none, none, none, none, none, some w8589, some w37,
  none, none, none, none, none, none, none, none, none, some w8613, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, none, some w6077, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w11201
]
private def group27_pathWords44 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 507416057905, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 299196965395, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690936100,
  508326064420, 0, 662875681060, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662836426870, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10327008561, 14404843041, 18693518881, 23211909921, 27793183521, 31770379041, 36341832241,
  41429730081, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793183506, 31770379026,
  0, 41429730066, 45507564306, 0, 0, 0, 18699810339, 24319058451, 27793183779,
  32374080019, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27289727268, 32374075684, 36345360676, 40926261540, 44400390436, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41398264389, 45507551541, 0, 0, 0,
  0, 0, 0, 32374075686, 36946650198, 41427286134, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36948873831, 40863351399, 45503300199, 0,
  0, 0, 0, 0, 0, 0, 0, 41426167416, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44343388041, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 0, 2775024417, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2775024420
]⟩

private def group27_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001078991639, group27_pathWords44, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group27_pathWords44.checked 19001078991639 = true from checked_of_cells (cells := group27_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w632, some w1, some w241, none, some w100, some w59, none, some w38, some w542, none, none,
  none, some w240, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w125, some w852,
  some w145, none, some w210, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w225, none, some w690, none,
  none, none, none, none, none, none, none, some w331, none, some w53, none, none,
  none, none, none, none, none, none, some w567, none, none, none, none, none,
  none, none, none, none, none, some w909, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6444, some w2492, some w1601, some w3161, some w188,
  some w4007, some w141, none, none, some w17, some w3823, some w2491, some w1600, some w3160, none, some w4819, some w142,
  none, none, none, none, none, some w1321, some w424, none, some w16, some w92, none, none,
  none, none, some w4772, some w5252, some w2021, some w3845, some w162, some w165, none, none, none, none,
  none, some w87, some w21, none, some w160, some w475, none, none, none, none, none, none,
  some w5008, some w3406, some w7409, some w192, none, none, none, none, none, none, none, some w5022,
  some w3168, some w619, none, none, none, none, none, none, none, none, some w5038, some w2990,
  none, none, none, none, none, none, none, none, none, some w5293, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w772, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6416, some w1051,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6422
]
private def group27_pathWords45 : PathTable 10 := ⟨#[
  0, 156138763825, 251665994785, 299196965665, 0, 444690813985, 517983327265, 0, 662372242465,
  728120906785, 0, 0, 0, 299196965650, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 389104939300, 444690936100,
  517985415460, 0, 662875681060, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517985280310, 0, 662836426870, 0, 0, 0, 0,
  0, 0, 0, 0, 591183090535, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662836426360, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 709778171785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18699810353, 24319058721, 27793183521, 32374088481, 36946990113,
  41429730081, 45507564321, 0, 0, 15729124674, 18699810354, 24319058706, 27793183506, 32374088466,
  0, 41429730066, 45507564306, 0, 0, 0, 0, 0, 27793183779,
  32374080019, 0, 40926265875, 45507564579, 0, 0, 0, 0, 24319058724,
  27289727268, 32374075684, 36949078308, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32374080054, 36948943158, 41427286134, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36948943719, 41427276647, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41427285624, 44361135736,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44361279369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891361, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2589339940, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2772571017
]⟩

private def group27_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001078993687, group27_pathWords45, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group27_pathWords45.checked 19001078993687 = true from checked_of_cells (cells := group27_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w231, some w30893, none, some w32242, some w11, none, none,
  none, some w2, some w136, none, some w30892, none, some w32241, none, none, none, none, none,
  some w5605, some w63, some w5895, none, none, some w0, none, none, none, none, some w7, none,
  some w384, none, some w210, none, none, none, none, none, none, some w4, some w211, none,
  some w5906, none, none, none, none, none, none, none, some w5, none, some w690, none,
  none, none, none, none, none, none, none, some w6, some w32245, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14, none, some w4342, none,
  some w4007, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w21, none, some w11486, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w170, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2203, none, some w12534, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1139, none, some w6862, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w9146
]
private def group27_pathWords46 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 444690940465, 507974877985, 0, 662841033505,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 507974877970, 0,
  662841033490, 0, 0, 0, 0, 0, 389104943635, 444690940435, 517985419795,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508326064420, 0, 662875681060, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 654819070885, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662836426870, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662872134535, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 23211909921, 0, 31770379041, 0,
  41429730081, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373936709, 0, 40926192549, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40853718375, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416069921, 0, 1984275233,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333, 0, 2587391557, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553357415
]⟩

private def group27_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001078997527, group27_pathWords46, 2, [0, 4, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group27_pathWords46.checked 19001078997527 = true from checked_of_cells (cells := group27_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells47 : List (Option (WordWitness 10)) := [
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
  some w14533, none, none, none, some w6417, some w17831, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2068, some w1539, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4128
]
private def group27_pathWords47 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 0, 0, 1519940385, 0, 0,
  0, 2589356833, 2772988705, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557678149, 2844209733, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2742441097
]⟩

private def group27_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001087509015, group27_pathWords47, 3, [0, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group27_pathWords47.checked 19001087509015 = true from checked_of_cells (cells := group27_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w120, some w440, none, some w423, some w13, none, none,
  none, some w2, none, some w119, none, none, none, some w12, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w852,
  some w112, none, some w122, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w1601, some w1260, some w5828,
  some w80, some w141, none, none, some w17, some w51, some w15, some w1600, some w1259, none, some w85, some w142,
  none, none, none, none, none, some w1321, some w424, none, some w16, some w92, none, none,
  none, none, some w73, some w3657, some w2021, some w502, some w162, some w365, none, none, none, none,
  none, some w87, some w21, none, none, none, none, none, none, none, none, none,
  some w96, some w23, some w1710, some w1069, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, some w1895, none, none, some w772, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4538, none, none, some w7804, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612
]
private def group27_pathWords48 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690940705, 508292641825, 0, 654820652065,
  728121033505, 0, 0, 0, 298089816850, 0, 444690940690, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690936100,
  508292641060, 0, 654820651300, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27793183521, 32374080289, 36345361441,
  40926266145, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793183506, 32374080274,
  0, 40926266130, 45507564306, 0, 0, 0, 0, 0, 27793183779,
  32374080019, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27788980516, 32374075684, 36345360676, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391773814, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 1736786721, 0,
  0, 2557891361, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1736782116, 0, 0, 2556047652, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830
]⟩

private def group27_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001104155447, group27_pathWords48, 3, [0, 3, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group27_pathWords48.checked 19001104155447 = true from checked_of_cells (cells := group27_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w231, some w1543, none, some w1253, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w310,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w112, none, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w3822, some w14, some w987, some w275, some w7902,
  some w353, some w41, none, none, some w17, some w51, some w15, none, some w289, none, some w363, none,
  none, none, none, some w4564, some w2667, some w2749, some w424, none, some w16, some w176, none, none,
  none, none, some w73, some w3657, some w956, some w502, some w1325, some w6511, none, none, none, none,
  none, some w146, some w21, none, some w4610, none, none, none, none, none, none, none,
  some w159, some w23, some w2151, some w1069, none, none, none, none, none, none, none, some w200,
  some w18869, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, some w6393, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14554, none, none, some w7804, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w24694
]
private def group27_pathWords49 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690940465, 507415927345, 0, 654817122865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 299196965395, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  508292641060, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18699810337, 23211909921, 27793183777, 31768290081, 36341832241,
  40926290721, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 31768290066,
  0, 40926290706, 0, 0, 0, 0, 18699810339, 24319058451, 27793183251,
  32374080019, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27788980516, 31768290084, 36345360676, 40926290724, 43774277716, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41390598021, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390594166, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40896762471, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 1736811297, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1736811300, 0, 0, 2556047652, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2556047654
]⟩

private def group27_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001104157335, group27_pathWords49, 3, [0, 3, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group27_pathWords49.checked 19001104157335 = true from checked_of_cells (cells := group27_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, some w1543, none, some w1253, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w310,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w852,
  some w112, none, some w122, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w8468, some w8469, some w3822, some w14, some w1601, some w275, some w7902,
  some w353, some w141, none, none, some w17, some w51, some w15, some w1600, some w289, none, some w363, some w142,
  none, none, none, some w4564, some w2667, some w1321, some w424, none, some w16, some w92, none, none,
  none, none, some w73, some w3657, some w2021, some w502, some w162, some w365, none, none, none, none,
  none, some w87, some w21, none, some w4610, some w919, none, none, none, none, none, none,
  some w8525, some w23, some w1710, some w1069, none, none, none, none, none, none, none, some w8557,
  some w18869, some w7993, none, none, none, none, none, none, none, none, some w8589, some w37,
  none, none, none, none, none, none, none, none, none, some w8613, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, none, none, none, none, some w14771, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3382
]
private def group27_pathWords50 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 507415927345, 0, 654817122865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 299196965395, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690936100,
  508292641060, 0, 654820651300, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10327008561, 14404843041, 18699810337, 23211909921, 27793183521, 31768290081, 36341832241,
  40926290721, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793183506, 31768290066,
  0, 40926290706, 45507564306, 0, 0, 0, 18699810339, 24319058451, 27793183779,
  32374080019, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27788980516, 32374075684, 36345360676, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41390598021, 45507551541, 0, 0, 0,
  0, 0, 0, 32374075686, 36946650198, 41391773814, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36948873831, 40896762471, 45505253991, 0,
  0, 0, 0, 0, 0, 0, 0, 41426167416, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44343388041, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 0, 0,
  0, 0, 2740483617, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844078372
]⟩

private def group27_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001104157463, group27_pathWords50, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group27_pathWords50.checked 19001104157463 = true from checked_of_cells (cells := group27_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w632, some w1, some w241, none, some w100, some w59, none, some w695, some w542, none, none,
  none, some w240, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w125, some w852,
  some w145, none, some w573, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w225, none, some w129, none,
  none, none, none, none, none, none, none, some w331, none, some w309, none, none,
  none, none, none, none, none, none, some w567, none, none, none, none, none,
  none, none, none, none, none, some w909, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6444, some w2492, some w1601, some w3161, some w188,
  some w28881, some w141, none, none, some w17, some w3823, some w2491, some w1600, some w3160, none, some w28880, some w142,
  none, none, none, none, none, some w1321, some w424, none, some w16, some w92, none, none,
  none, none, some w4772, some w3657, some w2021, some w3845, some w162, some w2550, none, none, none, none,
  none, some w87, some w21, none, some w160, some w475, none, none, none, none, none, none,
  some w5008, some w3406, some w1710, some w2303, none, none, none, none, none, none, none, some w5022,
  some w2393, some w4183, none, none, none, none, none, none, none, none, some w5038, some w2990,
  none, none, none, none, none, none, none, none, none, some w5293, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2735,
  none, none, none, none, some w772, some w2962, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w7274, some w3382,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group27_pathWords51 : PathTable 10 := ⟨#[
  0, 156138763825, 251665994785, 299196965665, 0, 444690813985, 517983327265, 0, 662338819105,
  728120906785, 0, 0, 0, 299196965650, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 389104939300, 444690936100,
  517985415460, 0, 662909104420, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517985280310, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591183090535, 0, 728085173095, 0, 0,
  0, 0, 0, 0, 0, 0, 662836426360, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 709778171785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18699810353, 24319058721, 27793183521, 32374088481, 36946990113,
  41431819041, 45507564321, 0, 0, 15729124674, 18699810354, 24319058706, 27793183506, 32374088466,
  0, 41431819026, 45507564306, 0, 0, 0, 0, 0, 27793183779,
  32374080019, 0, 40926265875, 45507564579, 0, 0, 0, 0, 24319058724,
  27788980516, 32374075684, 36949078308, 40926261540, 45505458468, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32374080054, 36948943158, 41391773814, 45505323318, 0, 0,
  0, 0, 0, 0, 0, 36948943719, 40890405735, 45505323879, 0,
  0, 0, 0, 0, 0, 0, 0, 41427285624, 44361135736,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44361279369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166500641, 0, 0, 0,
  0, 2557891361, 2844091169, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2555785508, 2844078372, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group27_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001104159511, group27_pathWords51, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group27_pathWords51.checked 19001104159511 = true from checked_of_cells (cells := group27_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w852,
  some w112, some w97, some w122, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w2967, some w3141, some w1443, some w14, some w1601, some w275, some w1575,
  some w353, some w141, none, none, some w17, some w51, some w15, some w1600, some w289, none, some w363, some w142,
  none, none, none, some w2286, none, some w2886, some w424, some w2760, some w16, some w2682, none, none,
  none, none, some w73, some w3657, some w2021, some w502, some w162, some w365, none, none, none, none,
  none, some w87, some w21, some w284, none, none, none, none, none, none, none, none,
  some w96, some w23, some w6498, some w1195, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w2897, some w37,
  none, none, none, none, none, none, none, none, none, some w2988, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, some w6393, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4538
]
private def group27_pathWords52 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690936100,
  508292641060, 591146415700, 654820651300, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575452721, 15728994081, 18583488289, 23211909921, 27793183521, 31768290081, 36946929441,
  40926290721, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793183506, 31768290066,
  0, 40926290706, 45507564306, 0, 0, 0, 18699809299, 0, 27289743891,
  32374080019, 36949094931, 40926265875, 45505475091, 0, 0, 0, 0, 23211909924,
  27788980516, 32374075684, 36345360676, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390602326, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390601816, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774338441, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 1736811297, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1736782116
]⟩

private def group27_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001104220951, group27_pathWords52, 3, [0, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group27_pathWords52.checked 19001104220951 = true from checked_of_cells (cells := group27_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w120, some w440, none, some w423, some w13, none, none,
  none, some w2, none, some w119, none, none, none, some w12, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w1378,
  some w112, none, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w129, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w1971, some w1260, some w5828,
  some w80, some w973, none, none, some w17, some w273, some w15, some w2168, some w1259, none, some w85, some w993,
  none, none, none, none, none, some w1321, some w424, none, some w16, some w333, none, none,
  none, none, some w432, some w3657, some w2538, some w502, some w4367, none, none, none, none, none,
  none, some w87, some w21, none, none, none, none, none, none, none, none, none,
  some w96, some w23, some w1250, some w1069, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1895, none, none, some w2738, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612
]
private def group27_pathWords53 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690940705, 508292641825, 0, 654820652065,
  728121033505, 0, 0, 0, 298089816850, 0, 444690940690, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 443868131620,
  508292641060, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27741758241, 32374080289, 36345361441,
  40926266145, 45507494689, 0, 0, 15729124674, 18648507154, 23211909906, 27741758226, 32374080274,
  0, 40926266130, 45507494674, 0, 0, 0, 0, 0, 27793183779,
  32374080019, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27788980516, 31551271204, 36345360676, 40925540644, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390589302, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1736786721, 0,
  0, 2557821729, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830
]⟩

private def group27_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001104679479, group27_pathWords53, 3, [0, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group27_pathWords53.checked 19001104679479 = true from checked_of_cells (cells := group27_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, some w143, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w112, none, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w11262, some w14, some w987, some w275, none,
  some w353, some w41, none, none, some w17, some w51, some w15, none, some w289, none, some w363, none,
  none, none, none, some w522, none, some w2749, some w424, none, some w16, some w176, none, none,
  none, none, some w73, some w3657, some w956, some w502, some w1325, some w326, none, none, none, none,
  none, some w146, some w21, none, some w282, none, none, none, none, none, none, none,
  some w159, some w23, some w2151, some w1069, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, some w6393, some w10010, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14554, some w3807, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1865
]
private def group27_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 508218087985, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  508292641060, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 17858714161, 23211909921, 27793183777, 31768290081, 0,
  40926290721, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 31768290066,
  0, 40926290706, 0, 0, 0, 0, 17807411619, 0, 27793183251,
  32374080019, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27788980516, 31768290084, 36345360676, 40926290724, 43774408276, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390594166, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 1736811297, 2023380001,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1736811300, 1985622308, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371350
]⟩

private def group27_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001108349591, group27_pathWords54, 3, [0, 3, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group27_pathWords54.checked 19001108349591 = true from checked_of_cells (cells := group27_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, some w143, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w1378,
  some w112, none, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w129, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w1971, some w275, none,
  some w353, some w41, none, none, some w17, some w273, some w15, some w2168, some w289, none, some w363, none,
  none, none, none, none, none, some w18329, some w424, none, some w16, some w333, none, none,
  none, none, some w432, some w3657, some w2538, some w502, some w4367, some w326, none, none, none, none,
  none, some w87, some w21, none, some w282, none, none, none, none, none, none, none,
  some w96, some w23, some w2025, some w1069, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, some w6393, some w9116, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7260, some w3807, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w12544
]
private def group27_pathWords55 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 508218087985, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 443868131620,
  508292641060, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27741758241, 31768290081, 0,
  40926290721, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27741758226, 31768290066,
  0, 40926290706, 0, 0, 0, 0, 0, 0, 27743846931,
  32374080019, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27788980516, 31551271204, 36345360676, 40925540644, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390606166, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 1736811297, 1971954465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1733964068, 1985622308, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2015443542
]⟩

private def group27_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001108873751, group27_pathWords55, 3, [0, 3, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group27_pathWords55.checked 19001108873751 = true from checked_of_cells (cells := group27_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells56 : List (Option (WordWitness 10)) := [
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
  none, none, none, some w522, none, some w3275, some w424, none, some w16, some w392, none, none,
  none, none, some w510, some w15054, some w2021, some w502, some w162, some w2174, none, none, none, none,
  none, some w146, some w1945, none, none, none, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w5774, none, some w11151, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w3263
]
private def group27_pathWords56 : PathTable 10 := ⟨#[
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
  0, 40926290706, 45507564306, 0, 0, 0, 17807411619, 0, 28079112723,
  32374080019, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  28079108388, 32374075684, 36345360676, 40926261540, 45506441508, 0, 0, 0, 0,
  0, 27793174821, 31819706661, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774137991, 0,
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
  0, 0, 0, 0, 0, 0, 0, 2586912103
]⟩

private def group27_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001137709975, group27_pathWords56, 3, [3, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group27_pathWords56.checked 19001137709975 = true from checked_of_cells (cells := group27_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells57 : List (Option (WordWitness 10)) := [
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
  none, none, none, none, none, none, none, none, none, none, none, some w23566,
  none, none, some w6398, none, some w7275, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3807, none, some w10031, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group27_pathWords57 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 0, 1168737825, 0, 0, 2019926817,
  0, 2556797729, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1985622308, 0, 2556797732, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group27_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001137711639, group27_pathWords57, 3, [0, 3, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group27_pathWords57.checked 19001137711639 = true from checked_of_cells (cells := group27_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w231, some w3429, none, some w4423, some w11, none, none,
  none, some w2, some w136, none, none, none, some w4422, none, none, none, none, none,
  some w5605, some w63, some w2690, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w122, none, none, none, none, none, none, some w4, some w198, none,
  some w5906, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, none, some w342, some w2535, none, none, none,
  some w28529, none, none, none, none, some w349, some w2592, none, none, none, some w28528, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w510, none, none, none, some w3543, none, none, none, none, none,
  none, none, none, none, some w28527, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6043, none, some w6387,
  some w1640, none, none, none, some w7275, none, none, none, none, some w9973, some w4310, none,
  none, none, some w11152, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2281, none, none, none, some w10031, none,
  none, none, none, none, none, none, none, none, some w7279
]
private def group27_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 444690940465, 509115449905, 0, 654819304225,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  654819304210, 0, 0, 0, 0, 0, 389104943635, 444690940435, 509115449875,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 654819070885, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 0, 18631729953, 22658261793, 0, 0, 0,
  40907416353, 0, 0, 0, 0, 18631729938, 22658261778, 0, 0,
  0, 40907416338, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23229772068,
  0, 0, 0, 40908763428, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 40907183013, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 610834993, 0, 1183425313, 1451860769, 0, 0,
  0, 2556797729, 0, 0, 0, 0, 1183425298, 1451860754, 0,
  0, 0, 2556797714, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1451860772, 0, 0, 0, 2556797732, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2586911845
]⟩

private def group27_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001137717783, group27_pathWords58, 2, [0, 1, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group27_pathWords58.checked 19001137717783 = true from checked_of_cells (cells := group27_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells59 : List (Option (WordWitness 10)) := [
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
  none, none, none, some w12778, none, some w3275, some w424, none, some w16, some w392, none, none,
  none, none, some w510, some w15053, some w3278, some w502, some w3543, none, none, none, none, none,
  none, some w146, some w1945, none, none, none, none, none, none, none, none, none,
  some w159, some w23, some w1250, some w9374, none, none, none, none, none, none, none, some w286,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w5577,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1865, none, some w612, none, none, none, none, none,
  none, none, none, none, some w3647
]
private def group27_pathWords59 : PathTable 10 := ⟨#[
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
  0, 40926290706, 0, 0, 0, 0, 17808394659, 0, 28079112723,
  32374080019, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  28040638756, 32318828836, 36345360676, 40908763428, 0, 0, 0, 0, 0,
  0, 27793174821, 31819706661, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390589302, 43774138246, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774138216,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371350, 0, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586911831
]⟩

private def group27_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001138234007, group27_pathWords59, 3, [5, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group27_pathWords59.checked 19001138234007 = true from checked_of_cells (cells := group27_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, some w3429, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, some w2690, none, none, some w0, none, none, none, none, some w7, some w109,
  some w1698, none, some w122, none, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w987, some w7886, none,
  some w353, some w41, none, none, some w17, some w349, some w15, none, none, none, some w363, none,
  none, none, none, some w522, none, some w3275, some w424, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w3278, some w502, some w3543, some w326, none, none, none, none,
  none, some w146, some w1945, none, some w282, none, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, some w149, some w6398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4967, some w3807, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1865
]
private def group27_pathWords60 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 509115449905, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 509115449875,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  509115306580, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27793183777, 31819715617, 0,
  40926290721, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 0,
  0, 40926290706, 0, 0, 0, 0, 17807411619, 0, 28079112723,
  32374080019, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 32318828836, 36345360676, 40908763428, 43774408276, 0, 0, 0, 0,
  0, 27793174821, 31819706661, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 1737073441, 2019926817,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1754935588, 1985622308, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371350
]⟩

private def group27_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001141904023, group27_pathWords60, 3, [0, 3, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group27_pathWords60.checked 19001141904023 = true from checked_of_cells (cells := group27_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells61 : List (Option (WordWitness 10)) := [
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
  none, some w671, some w21, none, some w282, none, none, none, none, none, none, none,
  some w96, some w23, some w10306, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1389, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w5774, none, some w11151, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5496
]
private def group27_pathWords61 : PathTable 10 := ⟨#[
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
  0, 28078969413, 32373936709, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41426167926, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45501986151, 0,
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
  0, 0, 0, 0, 0, 0, 0, 2552313191
]⟩

private def group27_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001141904151, group27_pathWords61, 3, [3, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group27_pathWords61.checked 19001141904151 = true from checked_of_cells (cells := group27_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells62 : List (Option (WordWitness 10)) := [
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
  none, none, some w510, some w15053, some w3278, some w502, some w3543, some w326, none, none, none, none,
  none, some w671, some w21, none, some w282, none, none, none, none, none, none, none,
  some w96, some w23, some w2025, some w9374, none, none, none, none, none, none, none, some w286,
  some w13125, some w1054, none, none, none, none, none, none, none, none, some w348, some w5577,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w12544, none, some w612, none, none, none, none, none,
  none, none, none, none, some w3647
]
private def group27_pathWords62 : PathTable 10 := ⟨#[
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
  28040638756, 32318828836, 36345360676, 40908763428, 43774408276, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390606166, 43774138246, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390605911, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774138216,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2015443542, 0, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586911831
]⟩

private def group27_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001142428183, group27_pathWords62, 3, [5, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group27_pathWords62.checked 19001142428183 = true from checked_of_cells (cells := group27_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group27_pathCells63 : List (Option (WordWitness 10)) := [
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
  none, none, some w6398, none, some w24907, some w6077, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2113, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6422
]
private def group27_pathWords63 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 0, 0, 0, 0, 2019926817,
  0, 2589360929, 2775024417, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553431399, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2772571017
]⟩

private def group27_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001146098199, group27_pathWords63, 3, [0, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group27_pathWords63.checked 19001146098199 = true from checked_of_cells (cells := group27_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch75 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group27_seed0, group27_seed1, group27_seed2, group27_seed3, group27_seed4, group27_seed5, group27_seed6, group27_seed7, group27_seed8, group27_seed9, group27_seed10, group27_seed11, group27_seed12, group27_seed13, group27_seed14, group27_seed15, group27_seed16, group27_seed17, group27_seed18, group27_seed19, group27_seed20, group27_seed21, group27_seed22, group27_seed23, group27_seed24, group27_seed25, group27_seed26, group27_seed27, group27_seed28, group27_seed29, group27_seed30, group27_seed31, group27_seed32, group27_seed33, group27_seed34, group27_seed35, group27_seed36, group27_seed37, group27_seed38, group27_seed39, group27_seed40, group27_seed41, group27_seed42, group27_seed43, group27_seed44, group27_seed45, group27_seed46, group27_seed47, group27_seed48, group27_seed49, group27_seed50, group27_seed51, group27_seed52, group27_seed53, group27_seed54, group27_seed55, group27_seed56, group27_seed57, group27_seed58, group27_seed59, group27_seed60, group27_seed61, group27_seed62, group27_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group28_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, some w3429, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, some w2690, none, none, some w0, none, none, none, none, some w7, some w109,
  some w112, none, some w122, none, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w2267, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w987, some w275, none,
  some w353, some w41, none, none, some w17, some w349, some w15, none, some w289, none, some w363, none,
  none, none, none, some w522, none, some w3275, some w424, none, some w16, some w392, none, none,
  none, none, some w510, some w3657, some w3278, some w502, some w3543, none, none, none, none, none,
  none, some w146, some w1945, none, none, none, none, none, none, none, none, none,
  some w159, some w23, some w2151, some w1069, none, none, none, none, none, none, none, some w200,
  some w35, some w5578, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w23923, some w3807, none, some w7804, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1865, none, some w612, none, none, none, none, none,
  none, none, none, none, some w3263
]
private def group28_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 509115449905, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 509115449875,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  508292641060, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249429095, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27793183777, 31768290081, 0,
  40926290721, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 31768290066,
  0, 40926290706, 0, 0, 0, 0, 17807411619, 0, 28079112723,
  32374080019, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27788980516, 32318828836, 36345360676, 40908763428, 0, 0, 0, 0, 0,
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
  0, 1750741284, 1985622308, 0, 2556047652, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371350, 0, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586912103
]⟩

private def group28_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001171264151, group28_pathWords0, 3, [3, 5, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group28_pathWords0.checked 19001171264151 = true from checked_of_cells (cells := group28_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells1 : List (Option (WordWitness 10)) := [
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
  none, none, some w510, some w3657, some w3278, some w502, some w3543, some w326, none, none, none, none,
  none, some w671, some w21, none, some w282, none, none, none, none, none, none, none,
  some w96, some w23, some w1710, some w1069, none, none, none, none, none, none, none, some w115,
  some w35, some w5578, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w12544, none, some w612, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group28_pathWords1 : PathTable 10 := ⟨#[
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
  27788980516, 32318828836, 36345360676, 40908763428, 43774408276, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391773814, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138471, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2015443542, 0, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group28_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001175458327, group28_pathWords1, 3, [5, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group28_pathWords1.checked 19001175458327 = true from checked_of_cells (cells := group28_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w30105, some w1, some w3, some w137, some w231, some w9443, some w31405, some w4423, some w11, none, none,
  none, some w2, some w136, none, none, none, some w4422, none, none, none, none, none,
  some w5605, some w63, some w5895, some w31404, none, some w0, none, none, none, none, some w7, some w2157,
  some w31071, none, some w122, some w135, none, none, none, none, none, some w4, some w211, none,
  some w5906, some w1680, none, none, none, none, none, none, some w31070, none, none, none,
  none, none, none, none, none, none, none, some w31504, none, none, none, none,
  none, none, none, none, none, none, some w31768, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4135, some w599, some w340, some w14, some w987, some w12951, some w7907,
  some w353, some w41, none, none, some w17, some w359, some w15, none, none, some w8532, some w363, none,
  none, none, none, some w134, some w2330, some w1321, some w424, some w9327, some w16, some w445, none, none,
  none, none, some w73, some w22, some w6123, some w502, some w1325, some w474, none, none, none, none,
  none, some w87, some w21, some w871, some w11486, some w3069, none, none, none, none, none, none,
  some w321, some w27893, none, none, none, none, none, none, none, none, none, some w376,
  some w28268, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w11074, none, none, none,
  none, some w12745, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4550
]
private def group28_pathWords2 : PathTable 10 := ⟨#[
  0, 178365159985, 251665994785, 298089816865, 362514326305, 444690940465, 517985419825, 581504242225, 654819304225,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  654819304210, 0, 0, 0, 0, 0, 389104943635, 444690940435, 517985419795,
  581504242195, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444682287700,
  517846836580, 0, 654820651300, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 654819070885, 700391650885, 0, 0, 0, 0,
  0, 0, 517846836550, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 588967990375, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 627394823800, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147827761, 15729124385, 18916942625, 23211909921, 27793183777, 32374088737, 36344013601,
  40926290721, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 0,
  36344013586, 40926290706, 0, 0, 0, 0, 18630611475, 22657143315, 27793183779,
  32374080019, 36949082643, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 32365427284, 36345360676, 40926290724, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650213, 40926192549, 43798525509, 0, 0, 0,
  0, 0, 0, 32373936710, 36810499398, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 39212176487, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1450742291,
  0, 0, 0, 0, 2844222499, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2737407845
]⟩

private def group28_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001607479831, group28_pathWords2, 3, [2, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group28_pathWords2.checked 19001607479831 = true from checked_of_cells (cells := group28_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells3 : List (Option (WordWitness 10)) := [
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
  none, some w149, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w11199,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9167
]
private def group28_pathWords3 : PathTable 10 := ⟨#[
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
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2775003428, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2772570998
]⟩

private def group28_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001607602711, group28_pathWords3, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group28_pathWords3.checked 19001607602711 = true from checked_of_cells (cells := group28_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w143, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w852,
  none, none, some w122, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4135, some w4562, some w291, some w14, some w1601, some w281, some w1421,
  some w353, some w141, none, none, some w17, some w51, some w15, some w1600, none, none, some w363, some w142,
  none, none, none, some w134, none, some w1321, some w424, some w3404, some w16, some w3070, none, none,
  none, none, some w73, some w22, some w2021, some w502, some w162, some w365, none, none, none, none,
  none, some w87, some w21, none, some w282, some w588, none, none, none, none, none, none,
  some w96, some w23, some w10306, some w13199, none, none, none, none, none, none, none, some w115,
  some w35, some w1389, none, none, none, none, none, none, none, none, some w140, some w1485,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4115,
  none, none, none, none, none, some w3963, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w5787
]
private def group28_pathWords4 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 508218087985, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690936100,
  0, 0, 654820651300, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147827761, 15659927841, 18630611505, 23211909921, 27793183521, 32373953569, 36344932641,
  40926290721, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793183506, 0,
  0, 40926290706, 45507564306, 0, 0, 0, 18630611475, 0, 27793183779,
  32374080019, 36345385491, 40926265875, 44400415251, 0, 0, 0, 0, 23211909924,
  27793174820, 32374075684, 36345360676, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41390606181, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41426167926, 44343400566, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1161467937, 0, 0, 0,
  0, 0, 2740353057, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2740353060
]⟩

private def group28_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001611666199, group28_pathWords4, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group28_pathWords4.checked 19001611666199 = true from checked_of_cells (cells := group28_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, some w143, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, some w122, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4135, some w414, some w274, some w14, some w302, some w1466, some w7913,
  some w353, some w41, none, none, some w17, some w273, some w15, some w303, none, none, some w363, none,
  none, none, none, some w134, none, some w18329, some w424, some w3404, some w16, some w333, none, none,
  none, none, some w432, some w22, some w6123, some w502, some w4367, some w326, none, none, none, none,
  none, some w87, some w21, none, some w282, some w588, none, none, none, none, none, none,
  some w96, some w23, some w2025, some w2899, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, some w149, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7260
]
private def group28_pathWords5 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 508218087985, 581519448625, 0,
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
  0, 40926290706, 0, 0, 0, 0, 18630611475, 0, 27743846931,
  32374080019, 36345385491, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 32365427284, 36345360676, 40925540644, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41390606181, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390606166, 43774478166, 0, 0,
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

private def group28_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001612190231, group28_pathWords5, 3, [0, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group28_pathWords5.checked 19001612190231 = true from checked_of_cells (cells := group28_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, some w143, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w2157,
  some w112, none, some w122, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4135, some w4562, some w291, some w14, some w987, some w275, some w7913,
  some w353, some w41, none, none, some w17, some w51, some w15, none, some w289, none, some w363, none,
  none, none, none, some w134, none, some w15037, some w424, some w3404, some w16, some w3070, none, none,
  none, none, some w73, some w3657, some w956, some w502, some w1325, some w326, none, none, none, none,
  none, some w87, some w21, none, some w282, some w588, none, none, none, none, none, none,
  some w96, some w23, some w1710, some w1069, none, none, none, none, none, none, none, some w115,
  some w35, some w4821, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, some w6393, some w10010, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14554, some w3807, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w12544
]
private def group28_pathWords6 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 508218087985, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444682287700,
  508292641060, 0, 654820651300, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147827761, 15659927841, 18630611505, 23211909921, 27793183777, 31768290081, 36345385521,
  40926290721, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 31768290066,
  0, 40926290706, 0, 0, 0, 0, 18630611475, 0, 27789005331,
  32374080019, 36345385491, 40926265875, 44400415251, 0, 0, 0, 0, 23211909924,
  27788980516, 31768290084, 36345360676, 40926290724, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41390606181, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391773814, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774477671, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 1736811297, 2023380001,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1736811300, 1985622308, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2015443542
]⟩

private def group28_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001645220375, group28_pathWords6, 3, [0, 3, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group28_pathWords6.checked 19001645220375 = true from checked_of_cells (cells := group28_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w6196, none, none, none, some w464, none, none,
  some w26, some w2, none, some w788, none, some w1044, none, some w50, none, none, none, some w3551,
  none, some w731, none, some w279, none, some w56, none, none, none, none, some w27, some w2157,
  none, some w4645, some w550, some w4660, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w5095,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w7844, some w683, none, none, none, some w11416, none, some w88,
  none, none, none, some w134, none, none, none, some w3404, none, some w3070, none, none,
  none, none, none, none, none, some w997, none, some w7423, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w114,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14465, some w2799, none, none,
  none, some w4314, none, some w9168, none, none, none, some w2800, none, none, none, some w24308,
  none, some w10075, none, none, none, none, none, none, none, some w6403, none, some w7821,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group28_pathWords7 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444682446145, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 444690940210, 0, 581519383090,
  0, 728121033010, 0, 0, 0, 279869613475, 0, 444690940195, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444682287700,
  0, 581526168340, 654820651540, 710406644500, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 709763438710, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15659927826, 18630611250, 0, 0, 0,
  36345385266, 0, 45507564562, 0, 0, 0, 18630611475, 0, 0,
  0, 36345385491, 0, 44400415251, 0, 0, 0, 0, 0,
  0, 0, 36345360916, 0, 44400415252, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 978745490, 1164413202, 0, 0,
  0, 2271585042, 0, 2775025938, 0, 0, 0, 1164413203, 0,
  0, 0, 2271586579, 0, 2775025939, 0, 0, 0, 0,
  0, 0, 0, 2271585044, 0, 2775025940, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group28_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001875907087, group28_pathWords7, 2, [1, 2, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group28_pathWords7.checked 19001875907087 = true from checked_of_cells (cells := group28_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w4634, some w31081, some w31407, some w4423, some w32679, none, none,
  none, some w2, some w136, none, none, some w31406, some w4422, some w32678, none, none, none, none,
  some w5605, some w63, some w5895, none, none, some w0, none, none, none, none, some w7, none,
  none, some w3566, some w122, some w3575, none, none, none, none, none, some w4, some w211, some w31399,
  some w5906, none, none, none, none, none, none, none, some w5, none, none, some w3574,
  none, none, none, none, none, none, none, some w6, none, some w32682, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10
]
private def group28_pathWords8 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 444683932705, 517873165345, 581504242465, 654819304225,
  709851910945, 0, 0, 0, 298089816850, 362514326290, 0, 0, 581504242450,
  654819304210, 709851910930, 0, 0, 0, 0, 389104943635, 444690940435, 517985419795,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581526171940, 654820651300, 710406648100, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 581500484005, 654819070885, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 709778184310, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 710349502855, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625
]⟩

private def group28_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19002144350743, group28_pathWords8, 1, []⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group28_pathWords8.checked 19002144350743 = true from checked_of_cells (cells := group28_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w632, some w15511, some w241, some w11658, some w231, some w31170, some w19643, none, some w3449, none, none,
  some w19350, some w240, some w11657, some w788, some w31169, some w31425, none, some w3448, none, none, none, none,
  none, some w63, none, some w945, none, some w0, none, none, none, none, some w5884, none,
  some w5894, none, none, none, none, none, none, none, none, none, none, some w31388,
  none, some w374, none, none, none, none, none, none, some w225, none, none, none,
  none, none, none, none, none, none, none, some w331, none, some w32681, none, none,
  none, none, none, none, none, none, some w567, none, none, none, none, none,
  none, none, none, none, none, some w909, none, none, none, none, none, none,
  none, none, none, none, none, none, some w18046, some w6444, some w1597, some w987, some w1444, some w9292,
  some w79, some w41, none, none, some w14884, some w3823, some w1616, some w1343, some w1465, some w12991, some w124, some w88,
  none, none, none, none, some w280, some w1354, some w424, some w12992, some w16, some w93, none, none,
  none, none, some w12846, none, some w18512, some w10247, none, some w546, none, none, none, none,
  none, none, some w18485, some w27740, some w564, some w1274, none, none, none, none, none, none,
  some w12949, some w3406, none, none, none, none, none, none, none, none, none, some w13047,
  some w3168, some w29509, none, none, none, none, none, none, none, none, some w13149, some w2990,
  none, none, none, none, none, none, none, none, none, some w13200, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w12556, none, none, some w3814, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w25290
]
private def group28_pathWords9 : PathTable 10 := ⟨#[
  0, 156138763825, 233951613985, 299196965665, 389104939585, 444690940465, 517985415745, 581526176305, 0,
  709903213345, 0, 0, 233951613970, 299196965650, 389104939330, 444690940210, 517985415490, 581526176050,
  0, 709903213330, 0, 0, 0, 0, 0, 444690940435, 0,
  581526176275, 0, 728121033235, 0, 0, 0, 0, 389104939540, 0,
  517985415700, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 581483710885, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517985280310, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591183090535, 0, 710332729735, 0, 0,
  0, 0, 0, 0, 0, 0, 662836426360, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 709778171785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 14621975873, 18699810353, 22708445985, 27793183777, 32367797025, 36345386017,
  40926265905, 45507564577, 0, 0, 14621975874, 18699810354, 22708445970, 27793183762, 32367797010,
  36345386002, 40926265650, 45507564562, 0, 0, 0, 0, 23211885075, 27793183763,
  32374080019, 36345386003, 40926265875, 45507564563, 0, 0, 0, 0, 24319058708,
  0, 32374088468, 36949078548, 0, 45507555860, 0, 0, 0, 0,
  0, 0, 32367580005, 36342679973, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32374079798, 36948943158, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36948939623, 41427276647, 44395743623, 0,
  0, 0, 0, 0, 0, 0, 0, 41427220088, 44361135736,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44360230793, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2023379986, 0, 0, 2839896850, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2772570983
]⟩

private def group28_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18728340181535, group28_pathWords9, 3, [1, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group28_pathWords9.checked 18728340181535 = true from checked_of_cells (cells := group28_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w1677, some w1, some w517, some w137, some w602, some w31093, some w70, some w4423, some w11, none, none,
  none, some w516, some w136, some w601, some w31092, some w69, some w4422, none, none, none, none, none,
  some w5605, some w63, some w5895, some w945, none, some w0, none, none, none, none, some w7, none,
  none, none, some w122, none, none, none, none, none, none, some w4, some w211, none,
  some w5906, some w178, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w987, some w4347, some w7907,
  some w353, some w41, none, none, some w17, some w359, some w15, some w9238, some w4346, some w8532, some w363, none,
  none, none, none, none, some w280, some w1321, some w424, some w9327, some w16, some w445, none, none,
  none, none, some w73, some w22, none, some w502, some w1325, none, none, none, none, none,
  none, some w87, some w21, some w871, some w11486, some w1168, none, none, none, none, none, none,
  some w321, some w23, none, some w918, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w10018, some w24585, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4756
]
private def group28_pathWords10 : PathTable 10 := ⟨#[
  0, 157176715825, 251665994785, 315804197665, 362514326305, 444684673825, 517885764385, 581519909665, 654819304225,
  728121033265, 0, 0, 0, 315804197650, 362514326290, 444684673810, 517885764370, 581519909650,
  654819304210, 0, 0, 0, 0, 0, 389104943635, 444690940435, 517985419795,
  581526176275, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 654819070885, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27793183777, 32367813409, 36344013601,
  40926290721, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 27792792114, 32367813394,
  36344013586, 40926290706, 0, 0, 0, 0, 0, 23211885075, 27793183779,
  32374080019, 36949082643, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36345360676, 40926290724, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650213, 40926192549, 43793352549, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2303042337, 2489688865, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586986104
]⟩

private def group28_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19003218092567, group28_pathWords10, 3, [0, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group28_pathWords10.checked 19003218092567 = true from checked_of_cells (cells := group28_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w1677, some w1, some w517, some w296, some w602, none, some w70, some w3720, some w11, none, none,
  some w26, some w516, some w285, some w601, none, some w69, some w3719, some w50, none, none, none, none,
  none, some w63, none, some w945, none, some w0, none, none, none, none, some w27, some w782,
  none, none, some w550, none, none, none, none, none, none, some w31, none, none,
  none, some w825, none, none, none, none, none, none, some w34, some w906, none, some w10463,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w17981, some w414, some w14945, some w14, some w2972, some w4347, some w2810,
  some w353, some w41, none, none, some w1477, some w14944, some w15, some w2971, some w4346, some w2752, some w363, some w88,
  none, none, none, none, some w280, some w2595, some w424, some w27715, some w16, some w333, none, none,
  none, none, some w1582, some w82, none, some w997, some w9344, none, none, none, none, none,
  none, some w239, some w86, none, none, some w3172, none, none, none, none, none, none,
  some w232, some w90, some w3166, some w11567, none, none, none, none, none, none, none, some w1552,
  some w113, none, none, none, none, none, none, none, none, none, some w1745, some w114,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3376,
  none, none, none, some w2488, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6867
]
private def group28_pathWords11 : PathTable 10 := ⟨#[
  0, 157176715825, 251665994785, 315804197665, 371390558785, 444684673825, 0, 581519909665, 654820651585,
  728121033265, 0, 0, 251665994770, 315804197650, 371390558530, 444684673810, 0, 581519909650,
  654820651330, 728121033010, 0, 0, 0, 0, 0, 444690940435, 0,
  581526176275, 0, 728121033235, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 700638136150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9823541809, 15729120289, 19737715489, 23211909921, 27737563937, 32367813409, 36327498529,
  40926290721, 45507564577, 0, 0, 15729120274, 19737715474, 23211909906, 27737563922, 32367813394,
  36327498514, 40926290706, 45507564562, 0, 0, 0, 0, 23211885075, 27238416915,
  32374080019, 36333765139, 40926265875, 45507494419, 0, 0, 0, 0, 23498207764,
  27793175060, 0, 36345360916, 40925540884, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 0, 43776575333, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41391572342, 43776575318, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1699324690,
  0, 0, 0, 2844218386, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2736866678
]⟩

private def group28_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19003218608671, group28_pathWords11, 3, [1, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group28_pathWords11.checked 19003218608671 = true from checked_of_cells (cells := group28_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w597, some w1651, some w517, none, some w602, none, some w70, none, some w5099, none, none,
  none, some w516, none, some w601, none, some w69, none, none, none, none, none, some w839,
  none, none, none, none, none, some w1547, none, none, none, none, some w8009, some w30680,
  some w11689, none, some w62, none, none, none, none, none, none, some w8020, none, none,
  none, none, none, none, none, none, none, none, some w8032, some w19616, some w2513, some w32468,
  none, none, none, none, none, none, none, some w8045, none, some w1279, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w306, none, none, none, none, none, none,
  none, none, none, none, none, some w10105, some w14890, some w14945, some w14, some w2972, some w4347, some w2810,
  some w353, some w5048, none, none, some w4767, some w14944, some w15, some w2971, some w4346, some w2752, some w363, none,
  none, none, none, some w26308, none, some w12866, some w2289, none, some w4799, some w13224, none, none,
  none, none, some w14981, some w26846, some w27139, none, some w584, some w326, none, none, none, none,
  none, some w11333, some w9260, none, some w282, none, none, none, none, none, none, none,
  some w12924, some w7898, some w2025, some w4009, none, none, none, none, none, none, none, some w15146,
  some w28457, some w10316, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2301, none, none,
  none, none, none, none, none, none, none, none, none, some w23366, none, none,
  none, some w1917, none, some w10018, none, none, none, none, none, none, none, some w3376,
  none, some w12579, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w17495
]
private def group28_pathWords12 : PathTable 10 := ⟨#[
  0, 173783947825, 251596797985, 315804197665, 0, 444684673825, 0, 581519909665, 0,
  727013884465, 0, 0, 0, 315804197650, 0, 444684673810, 0, 581519909650,
  0, 0, 0, 0, 0, 316307636755, 0, 0, 0,
  0, 0, 727013884435, 0, 0, 0, 0, 371382631060, 443894802580,
  508319312020, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444563958085, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 515953562710, 558675608950, 637168330870, 700390655350, 0, 0, 0,
  0, 0, 0, 0, 558675608935, 0, 700390655335, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700390532425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10860403249, 15724804129, 19737715489, 23211909921, 27737563937, 32367813409, 36327498529,
  40926290721, 45438367777, 0, 0, 15724799874, 19737715474, 23211909906, 27737563922, 32367813394,
  36327498514, 40926290706, 0, 0, 0, 0, 19769295379, 0, 27737555475,
  31764087315, 0, 39819117075, 45438435859, 0, 0, 0, 0, 23490280084,
  27785247316, 31577942164, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27785406789, 32247097669, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32249648214, 34917225558, 41390606166, 43774415958, 0, 0,
  0, 0, 0, 0, 0, 34917225559, 40837031271, 43774415959, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43797407049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 680811057, 0, 0, 0, 1699324705, 0,
  2303042337, 0, 0, 0, 0, 0, 0, 0, 1699324690,
  0, 2303042322, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2184877142
]⟩

private def group28_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19003222802951, group28_pathWords12, 3, [0, 1, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group28_pathWords12.checked 19003222802951 = true from checked_of_cells (cells := group28_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w231, none, some w4855, some w3720, some w11, none, none,
  some w26, some w2, some w285, some w788, none, some w4854, some w3719, some w50, none, none, none, some w476,
  none, some w63, none, none, none, some w0, none, none, none, none, some w27, some w3558,
  none, some w689, some w550, some w580, none, none, none, none, none, some w2997, none, none,
  none, none, none, none, none, none, none, none, some w3307, none, none, some w19861,
  none, none, none, none, none, none, none, some w3309, none, none, none, none,
  none, none, none, none, none, none, some w3321, none, none, none, none, none,
  none, none, none, none, none, some w3326, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w2748, some w1466, some w350,
  some w353, some w41, none, none, some w17, some w51, some w15, some w2807, some w1920, some w360, some w363, some w88,
  none, none, none, some w522, none, some w368, some w424, none, some w16, some w176, none, none,
  none, none, some w201, some w82, some w6920, some w997, some w1116, some w920, none, none, none, none,
  none, some w146, some w5261, none, none, none, none, none, none, none, none, none,
  some w159, some w5836, none, some w3170, none, none, none, none, none, none, none, some w200,
  some w6499, some w19073, none, none, none, none, none, none, none, none, some w234, some w6956,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2063, none, some w12524, none, none,
  none, some w4558, none, none, none, none, none, some w3646, none, none, none, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w10065
]
private def group28_pathWords13 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690940465, 0, 581525189185, 654820651585,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 444690940210, 0, 581525188930,
  654820651330, 728121033010, 0, 0, 0, 279800416675, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 444686021140,
  0, 581525189140, 654820651540, 728121025300, 0, 0, 0, 0, 0,
  444690797605, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982995030, 0, 0, 700417677430, 0, 0, 0,
  0, 0, 0, 0, 591146526055, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662251394680, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700417664905,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27792876321, 32374080049, 36345324321,
  40926290721, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27792876306, 32374079794,
  36345324306, 40926290706, 45507564562, 0, 0, 0, 17807411619, 0, 27792851475,
  32374080019, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 32369160724, 36345360916, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373937189, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946657878, 0, 43774220406, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390712167, 43776104839, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43776104056,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413347, 0,
  1737052691, 0, 0, 0, 2844222755, 0, 0, 0, 0,
  0, 1704604180, 0, 0, 0, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2737150070
]⟩

private def group28_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19005365568159, group28_pathWords13, 3, [2, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group28_pathWords13.checked 19005365568159 = true from checked_of_cells (cells := group28_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, none, none, none, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1026,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w1983,
  none, some w172, some w122, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w2748, some w1466, some w350,
  some w353, some w41, none, none, some w436, some w51, some w15, some w2807, some w1413, some w360, some w363, some w1132,
  none, none, none, some w522, none, some w368, some w424, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w4350, some w502, some w1225, some w1131, none, none, none, none,
  none, some w400, some w21, none, none, none, none, none, none, none, none, none,
  some w479, some w23, none, some w5860, none, none, none, none, none, none, none, some w662,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w711, some w37,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2063, none, some w12524, none, none,
  none, some w2166, none, none, none, none, none, some w1684, none, none, none, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17772
]
private def group28_pathWords14 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 0, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 283826948515, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444686020900,
  0, 581525188900, 654820651300, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27792876321, 32374080049, 36345324321,
  40926290721, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 27792876306, 32373937474,
  36345324306, 40926290706, 45507563826, 0, 0, 0, 17807411619, 0, 27792851475,
  32374080019, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32369160484, 36345360676, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 0, 43789949046, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413347, 0,
  1737052691, 0, 0, 0, 2844222739, 0, 0, 0, 0,
  0, 1704603940, 0, 0, 0, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2736101494
]⟩

private def group28_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19005365568215, group28_pathWords14, 3, [2, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group28_pathWords14.checked 19005365568215 = true from checked_of_cells (cells := group28_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, none, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w1983,
  none, some w172, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w6443, some w14, some w2748, some w1466, some w350,
  some w353, some w41, none, none, some w17, some w51, some w15, some w2807, none, some w360, some w363, none,
  none, none, none, some w2286, none, some w368, some w424, some w2760, some w16, some w176, none, none,
  none, none, some w73, some w22, some w4350, some w502, some w1325, some w7417, none, none, none, none,
  none, some w146, some w21, some w284, none, none, none, none, none, none, none, none,
  some w159, some w23, some w5027, some w6171, none, none, none, none, none, none, none, some w200,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, some w12458, none,
  none, some w149, none, none, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12524, none, none,
  none, some w9176, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2206
]
private def group28_pathWords15 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 0, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444686020900,
  0, 581525188900, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18699809329, 23211909921, 27792876321, 32374080049, 36345324321,
  40926290721, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27792876306, 0,
  36345324306, 40926290706, 0, 0, 0, 0, 18699809299, 0, 27792851475,
  32374080019, 36949094931, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32369160484, 36345360676, 40926290724, 43774347604, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946650981, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40921807446, 43774347606, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 982869793, 0, 0, 1737073441, 0,
  0, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1737052691, 0, 0, 0, 2841014803, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844206166
]⟩

private def group28_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19005365633687, group28_pathWords15, 3, [0, 2, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group28_pathWords15.checked 19005365633687 = true from checked_of_cells (cells := group28_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w852,
  none, some w172, some w122, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1443, some w14, some w1601, some w281, some w350,
  some w353, some w141, none, none, some w17, some w51, some w15, some w1600, none, some w360, some w363, some w142,
  none, none, none, some w2286, none, some w368, some w424, some w2760, some w16, some w92, none, none,
  none, none, some w73, some w3272, some w2021, some w502, some w162, some w365, none, none, none, none,
  none, some w87, some w21, some w284, none, none, none, none, none, none, none, none,
  some w96, some w23, some w5027, some w1195, none, none, none, none, none, none, none, some w115,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6839,
  none, some w4749, none, none, none, some w25175, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1684, none, none, none, some w25176,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3055
]
private def group28_pathWords16 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690936100,
  0, 581525188900, 654820651300, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18583488289, 23211909921, 27793183521, 32373953569, 36345324321,
  40926290721, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793183506, 0,
  36345324306, 40926290706, 45507564306, 0, 0, 0, 18699809299, 0, 27792851475,
  32374080019, 36949094931, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27792847140, 32374075684, 36345360676, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40921807446, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1168738081, 0, 1737052961, 0,
  0, 0, 2740553505, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704603940, 0, 0, 0, 2740553508, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205910
]⟩

private def group28_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19005365633815, group28_pathWords16, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group28_pathWords16.checked 19005365633815 = true from checked_of_cells (cells := group28_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, none, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w1983,
  none, some w172, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w2748, some w1466, some w350,
  some w353, some w41, none, none, some w17, some w273, some w15, some w2807, none, some w360, some w363, none,
  none, none, none, some w522, none, some w368, some w424, none, some w16, some w333, none, none,
  none, none, some w432, some w3975, some w4350, some w502, some w4367, none, none, none, none, none,
  none, some w146, some w21, none, none, none, none, none, none, none, none, none,
  some w159, some w23, some w1250, some w3170, none, none, none, none, none, none, none, some w286,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14473, none,
  none, some w5770, none, none, none, some w1671, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12524, none, none,
  none, some w14855, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3960
]
private def group28_pathWords17 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 0, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444686020900,
  0, 581525188900, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27792876321, 32374080049, 36345324321,
  40926290721, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27792876306, 0,
  36345324306, 40926290706, 0, 0, 0, 0, 17807411619, 0, 27792851475,
  32374080019, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27742843172, 32369160484, 36345360676, 40925540644, 0, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390589302, 43774220406, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983069985, 0, 0, 1733927713, 0,
  0, 0, 2844218401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1737052691, 0, 0, 0, 2844217875, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2735883638
]⟩

private def group28_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19005366092439, group28_pathWords17, 3, [0, 2, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group28_pathWords17.checked 19005366092439 = true from checked_of_cells (cells := group28_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, none, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w1983,
  none, some w172, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w2748, some w1466, some w350,
  some w353, some w41, none, none, some w17, some w273, some w15, some w2807, none, some w360, some w363, none,
  none, none, none, some w2286, none, some w368, some w424, some w2760, some w16, some w333, none, none,
  none, none, some w432, some w3975, some w4350, some w502, some w4367, some w7417, none, none, none, none,
  none, some w87, some w21, some w284, none, none, none, none, none, none, none, none,
  some w96, some w23, some w5027, some w6171, none, none, none, none, none, none, none, some w286,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, some w12458, none,
  none, some w5770, none, none, none, some w1671, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w11087, none, none,
  none, some w9176, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2206
]
private def group28_pathWords18 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 0, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444686020900,
  0, 581525188900, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27792876321, 32374080049, 36345324321,
  40926290721, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27792876306, 0,
  36345324306, 40926290706, 0, 0, 0, 0, 18699809299, 0, 27792851475,
  32374080019, 36949094931, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27742843172, 32369160484, 36345360676, 40925540644, 43774347604, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40921807446, 43774347606, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 982869793, 0, 0, 1733927713, 0,
  0, 0, 2844218401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1704489491, 0, 0, 0, 2841014803, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844206166
]⟩

private def group28_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19005366157847, group28_pathWords18, 3, [0, 2, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group28_pathWords18.checked 19005366157847 = true from checked_of_cells (cells := group28_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, none, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w1983,
  some w112, some w172, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w2748, some w275, some w350,
  some w353, some w41, none, none, some w17, some w51, some w15, some w2807, some w289, some w360, some w363, none,
  none, none, none, some w522, none, some w368, some w424, none, some w16, some w176, none, none,
  none, none, some w73, some w3657, some w4350, some w502, some w1325, none, none, none, none, none,
  none, some w146, some w21, none, none, none, none, none, none, none, none, none,
  some w159, some w23, some w2151, some w1069, none, none, none, none, none, none, none, some w200,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4746, none,
  none, some w6393, none, none, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7781, none, none,
  none, some w5792, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12647
]
private def group28_pathWords19 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 0, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444686020900,
  508292641060, 581525188900, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27792876321, 31768290081, 36345324321,
  40926290721, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27792876306, 31768290066,
  36345324306, 40926290706, 0, 0, 0, 0, 17807411619, 0, 27792851475,
  32374080019, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27788980516, 32369160484, 36345360676, 40926290724, 0, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390594166, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983061537, 0, 0, 1736811297, 0,
  0, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1736786451, 0, 0, 0, 2844082707, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2735888502
]⟩

private def group28_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19005399122583, group28_pathWords19, 3, [0, 2, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group28_pathWords19.checked 19005399122583 = true from checked_of_cells (cells := group28_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, none, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w1983,
  some w112, some w172, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w2967, some w3141, some w6443, some w14, some w2748, some w275, some w350,
  some w353, some w41, none, none, some w17, some w51, some w15, some w2807, some w289, some w360, some w363, none,
  none, none, none, some w2286, none, some w368, some w424, some w2760, some w16, some w2682, none, none,
  none, none, some w73, some w3657, some w4350, some w502, some w1325, some w7417, none, none, none, none,
  none, some w87, some w21, some w284, none, none, none, none, none, none, none, none,
  some w96, some w23, some w6498, some w6171, none, none, none, none, none, none, none, some w115,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w2897, some w37,
  none, none, none, none, none, none, none, none, none, some w2988, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, some w6393, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1684
]
private def group28_pathWords20 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 0, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444686020900,
  508292641060, 581525188900, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575452721, 15728994081, 18699809329, 23211909921, 27792876321, 31768290081, 36345324321,
  40926290721, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27792876306, 31768290066,
  36345324306, 40926290706, 0, 0, 0, 0, 18699809299, 0, 27792851475,
  32374080019, 36949094931, 40926265875, 45505475091, 0, 0, 0, 0, 23211909924,
  27788980516, 32369160484, 36345360676, 40926290724, 43774347604, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390602326, 43774347606, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41390601816, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774338441, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 1736811297, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704603940
]⟩

private def group28_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19005399187991, group28_pathWords20, 3, [0, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group28_pathWords20.checked 19005399187991 = true from checked_of_cells (cells := group28_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, none, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w1983,
  some w112, some w172, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w129, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w2748, some w275, some w350,
  some w353, some w41, none, none, some w17, some w273, some w15, some w2807, some w289, some w360, some w363, none,
  none, none, none, none, none, some w368, some w424, none, some w16, some w333, none, none,
  none, none, some w432, some w3657, some w4350, some w502, some w4367, none, none, none, none, none,
  none, some w87, some w21, none, none, none, none, none, none, none, none, none,
  some w96, some w23, some w1250, some w1069, none, none, none, none, none, none, none, some w286,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4746, none,
  none, some w6393, none, none, none, some w1671, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7781, none, none,
  none, some w5792, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3960
]
private def group28_pathWords21 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 0, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444686020900,
  508292641060, 581525188900, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249429110, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27792876321, 31768290081, 36345324321,
  40926290721, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27792876306, 31768290066,
  36345324306, 40926290706, 0, 0, 0, 0, 0, 0, 27792851475,
  32374080019, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27788980516, 32369160484, 36345360676, 40925540644, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390589302, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983061537, 0, 0, 1736811297, 0,
  0, 0, 2844218401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1736786451, 0, 0, 0, 2844082707, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2735883638
]⟩

private def group28_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19005399646743, group28_pathWords21, 3, [0, 2, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group28_pathWords21.checked 19005399646743 = true from checked_of_cells (cells := group28_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w1677, some w1, some w517, some w296, some w602, none, some w70, some w3720, some w11, none, none,
  some w26, some w516, some w285, some w601, none, some w69, some w3719, some w50, none, none, none, none,
  none, some w63, none, some w945, none, some w0, none, none, none, none, some w27, some w3558,
  none, some w689, some w550, none, none, none, none, none, none, some w31, none, none,
  none, some w825, none, none, none, none, none, none, some w34, none, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w7015, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w18155, some w14, some w2748, some w4347, some w350,
  some w353, some w41, none, none, some w17, some w10122, some w15, some w2807, some w4346, some w360, some w363, some w88,
  none, none, none, none, some w280, some w368, some w424, some w3403, some w16, some w93, none, none,
  none, none, some w201, some w82, some w6920, some w997, some w3286, none, none, none, none, none,
  none, some w239, some w86, none, none, some w3172, none, none, none, none, none, none,
  some w232, some w90, none, some w1770, none, none, none, none, none, none, none, some w268,
  some w113, some w8602, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w12579, none, some w1760, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group28_pathWords22 : PathTable 10 := ⟨#[
  0, 157176715825, 251665994785, 315804197665, 371390558785, 444684673825, 0, 581519909665, 654820651585,
  728121033265, 0, 0, 251665994770, 315804197650, 371390558530, 444684673810, 0, 581519909650,
  654820651330, 728121033010, 0, 0, 0, 0, 0, 444690940435, 0,
  581526176275, 0, 728121033235, 0, 0, 0, 0, 371390558740, 444686021140,
  0, 581525189140, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700638123640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 19737762353, 23211909921, 27792876321, 32367813409, 36345324321,
  40926290721, 45507564577, 0, 0, 15729124674, 19737762354, 23211909906, 27792876306, 32367813394,
  36345324306, 40926290706, 45507564562, 0, 0, 0, 0, 23211885075, 27792851475,
  32374080019, 36345299475, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32369160724, 36345360916, 40926290708, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 0, 43776575333, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 43789883510, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43789882727, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2303042322, 0, 2844222786, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group28_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19007513051679, group28_pathWords22, 3, [1, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group28_pathWords22.checked 19007513051679 = true from checked_of_cells (cells := group28_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w1677, some w1, some w517, none, some w602, none, some w70, none, some w11, none, none,
  none, some w516, none, some w601, none, some w69, none, none, none, none, none, none,
  none, some w63, none, some w945, none, some w0, none, none, none, none, some w7, some w1983,
  none, some w172, some w122, none, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, some w185, none, some w2230,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w2404, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w17981, some w414, some w14945, some w14, some w2748, some w4347, some w2810,
  some w353, some w41, none, none, some w17, some w14944, some w15, some w2807, some w4346, some w2752, some w363, none,
  none, none, none, none, some w280, some w368, some w424, some w3403, some w16, some w333, none, none,
  none, none, some w432, some w3975, some w4350, some w502, some w4367, none, none, none, none, none,
  none, some w87, some w21, none, none, some w1168, none, none, none, none, none, none,
  some w96, some w23, some w1250, some w4013, none, none, none, none, none, none, none, some w286,
  some w35, some w5040, none, none, none, none, none, none, none, none, some w355, some w15376,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23881, none, some w1223,
  none, some w8465, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140, none, some w11177, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2018
]
private def group28_pathWords23 : PathTable 10 := ⟨#[
  0, 157176715825, 251665994785, 315804197665, 0, 444684673825, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 315804197650, 0, 444684673810, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  581526176275, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444686020900,
  0, 581525188900, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 700386477910, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386465400, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9823541809, 15729120289, 19737715489, 23211909921, 27792876321, 32367813409, 36327498529,
  40926290721, 45507564577, 0, 0, 15729124674, 19737715474, 23211909906, 27792876306, 32367813394,
  36327498514, 40926290706, 0, 0, 0, 0, 0, 23211885075, 27792851475,
  32374080019, 36345299475, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27742843172, 32369160484, 36345360676, 40925540644, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390589302, 43793352534, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 43774154087, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774154104,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1733902867, 0, 2271560211, 0, 2844218403, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262, 0, 2735884630, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883640
]⟩

private def group28_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19007513575959, group28_pathWords23, 3, [2, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group28_pathWords23.checked 19007513575959 = true from checked_of_cells (cells := group28_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w231, some w19583, some w1457, some w3720, some w11, none, none,
  some w26, some w2, some w285, some w788, some w19582, some w9451, some w3719, some w50, none, none, none, none,
  none, some w63, none, some w219, none, some w0, none, none, none, none, some w27, none,
  some w9440, none, some w550, none, none, none, none, none, none, some w31, none, some w846,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w987, some w3983, some w7368,
  some w353, some w41, none, none, some w17, some w51, some w15, some w1343, some w4154, some w10221, some w363, some w88,
  none, none, none, none, none, some w1354, some w297, some w12995, some w16, some w93, none, none,
  none, none, some w201, some w82, some w18492, some w997, some w3286, none, none, none, none, none,
  none, some w239, some w1402, some w2978, none, none, none, none, none, none, none, none,
  some w232, some w90, none, none, none, none, none, none, none, none, none, some w268,
  some w113, some w3548, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3805, none, none, none,
  none, some w4314, none, none, none, none, none, none, none, none, none, some w1223
]
private def group28_pathWords24 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690940465, 517918569025, 581593023025, 654820651585,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 444690940210, 517918568770, 581593022770,
  654820651330, 728121033010, 0, 0, 0, 0, 0, 444690940435, 0,
  581593022995, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  517918568980, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27793183777, 32369910561, 36349563937,
  40926290721, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793183762, 32369910546,
  36349563922, 40926290706, 45507564562, 0, 0, 0, 0, 0, 27793183763,
  32369885715, 36349563923, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32369910548, 36345360916, 40926290708, 0, 0, 0, 0, 0,
  0, 27793174853, 31837069637, 36349555013, 0, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43776305543, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 982930450, 0, 0, 0,
  0, 2271585042, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271560211
]⟩

private def group28_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19009660535327, group28_pathWords24, 3, [1, 2, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group28_pathWords24.checked 19009660535327 = true from checked_of_cells (cells := group28_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w120, some w1379, some w358, some w423, some w13, none, none,
  none, some w2, none, some w119, none, some w357, none, some w12, none, none, none, none,
  none, some w63, none, some w219, none, some w0, none, none, none, none, some w7, some w852,
  some w513, some w4411, some w122, some w67, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w1601, some w902, some w8541,
  some w80, some w141, none, none, some w17, some w51, some w15, some w1600, some w917, some w8540, some w85, some w142,
  none, none, none, none, none, some w1321, some w297, some w11420, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1792, some w502, some w162, some w365, none, none, none, none,
  none, some w87, some w532, some w1188, none, none, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1747, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, none, none, some w772, some w1537, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w10027, some w2590,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2530
]
private def group28_pathWords25 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690940705, 517918569505, 581593023265, 654820652065,
  728121033505, 0, 0, 0, 298089816850, 0, 444690940690, 0, 581593023250,
  0, 728121033490, 0, 0, 0, 0, 0, 444690940435, 0,
  581593022995, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690936100,
  517918568740, 581593018660, 654820651300, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27793183521, 32369885985, 36349563681,
  40926266145, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793183506, 32369885970,
  36349563666, 40926266130, 45507564306, 0, 0, 0, 0, 0, 27793183779,
  32369885715, 36349563939, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32369881380, 36345360676, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793082759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 0,
  0, 2557891361, 2841985825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2522493220, 2841981220, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883625
]⟩

private def group28_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19009660535607, group28_pathWords25, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group28_pathWords25.checked 19009660535607 = true from checked_of_cells (cells := group28_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w990, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, some w219, none, some w0, none, none, none, none, some w7, some w852,
  some w513, some w4411, some w122, some w67, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w1601, some w3983, some w8541,
  some w353, some w141, none, none, some w17, some w51, some w15, some w1600, some w4154, some w8540, some w363, some w142,
  none, none, none, some w522, none, some w2749, some w297, some w11419, some w16, some w176, none, none,
  none, none, some w73, some w22, some w1792, some w502, some w162, some w365, none, none, none, none,
  none, some w146, some w532, some w1819, none, none, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, some w3855, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, none, some w2659, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1476
]
private def group28_pathWords26 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 581592896545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  581593022995, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690936100,
  517918568740, 581593018660, 654820651300, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27793183521, 32369910561, 36349563681,
  40926290721, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793183506, 32369910546,
  36349563666, 40926290706, 45507564306, 0, 0, 0, 17807411619, 0, 27793183251,
  32369885715, 36349563411, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32369881380, 36345360676, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793174821, 31837065797, 36349554981, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774208391, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 0,
  2271585057, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271555876
]⟩

private def group28_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19009660535703, group28_pathWords26, 3, [0, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group28_pathWords26.checked 19009660535703 = true from checked_of_cells (cells := group28_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, none, some w1457, none, some w11, none, none,
  none, some w2, none, some w661, none, some w6561, none, none, none, none, none, some w1026,
  none, some w63, none, some w219, none, some w0, none, none, none, none, some w7, some w3303,
  some w513, some w31444, some w122, some w667, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w971, none, some w139, some w14, some w987, some w3983, some w7368,
  some w353, some w41, none, none, some w436, some w51, some w15, some w11336, some w4154, some w27806, some w363, some w1132,
  none, none, none, none, none, some w12879, some w297, some w27805, some w16, some w1251, none, none,
  none, none, some w73, some w22, some w8515, some w502, some w1225, some w1131, none, none, none, none,
  none, some w400, some w532, some w5015, none, none, none, none, none, none, none, none,
  some w479, some w23, none, none, none, none, none, none, none, none, none, some w662,
  some w35, some w7419, none, none, none, none, none, none, none, none, some w711, some w37,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, none, some w2659, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w5215
]
private def group28_pathWords27 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 0, 581593023025, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 581592880450,
  0, 0, 0, 0, 0, 283826948515, 0, 444690940435, 0,
  581593022995, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690928420,
  517918568740, 581593010980, 654820651300, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 0, 18630613553, 23211909921, 27793183777, 32369910561, 36349563937,
  40926290721, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 27793183026, 32369910546,
  36349563186, 40926290706, 45507563826, 0, 0, 0, 0, 0, 27793183011,
  32369885715, 36349563171, 40926265875, 45507563811, 0, 0, 0, 0, 23211909924,
  27793174820, 32369873700, 36345360676, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 31837065797, 36349555221, 0, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41390589287, 43789937031, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 0,
  2271585057, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271548196
]⟩

private def group28_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19009660535383, group28_pathWords27, 3, [0, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group28_pathWords27.checked 19009660535383 = true from checked_of_cells (cells := group28_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w231, some w2613, some w1457, some w1253, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w310,
  none, some w63, none, some w219, none, some w0, none, none, none, none, some w7, some w109,
  some w513, some w1039, some w122, none, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w3822, some w14, some w987, some w3983, some w7368,
  some w353, some w41, none, none, some w17, some w51, some w15, none, some w4154, none, some w363, none,
  none, none, none, some w4564, some w2667, some w2749, some w297, some w11419, some w16, some w176, none, none,
  none, none, some w73, some w22, some w9270, some w502, some w1325, none, none, none, none, none,
  none, some w146, some w532, some w1819, some w6149, none, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, some w3855, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, none, some w2659, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3808, some w10027, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1966
]
private def group28_pathWords28 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690940465, 517915040305, 581593023025, 654817122865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 299196965395, 0, 444690940435, 0,
  581593022995, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517918568740, 581592879700, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18699810337, 23211909921, 27793183777, 32369910561, 36349563937,
  40926290721, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32369910546,
  0, 40926290706, 0, 0, 0, 0, 18699810339, 24319058451, 27793183251,
  32369885715, 36349563411, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32369910564, 36345360676, 40926290724, 0, 0, 0, 0, 0,
  0, 27793174821, 31837065797, 36349554981, 40926057381, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774208391, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 0,
  2271585057, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271585060, 2522493220, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586912376
]⟩

private def group28_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19009660537495, group28_pathWords28, 3, [0, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group28_pathWords28.checked 19009660537495 = true from checked_of_cells (cells := group28_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, some w2613, some w990, some w1253, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w310,
  none, some w63, none, some w219, none, some w0, none, none, none, none, some w7, some w852,
  some w513, some w4411, some w122, some w67, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w8468, some w8469, some w3822, some w14, some w1601, some w3983, some w8541,
  some w353, some w141, none, none, some w17, some w51, some w15, some w1600, some w4154, some w8540, some w363, some w142,
  none, none, none, some w4564, some w2667, some w1321, some w297, some w11420, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1792, some w502, some w162, some w365, none, none, none, none,
  none, some w87, some w532, some w1188, some w6149, some w919, none, none, none, none, none, none,
  some w8525, some w23, none, none, none, none, none, none, none, none, none, some w8557,
  some w35, some w29486, none, none, none, none, none, none, none, none, some w8589, some w37,
  none, none, none, none, none, none, none, none, none, some w8613, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, none, none, none, some w4129, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2590
]
private def group28_pathWords29 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 517915040305, 581592896545, 654817122865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 299196965395, 0, 444690940435, 0,
  581593022995, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690936100,
  517918568740, 581593018660, 654820651300, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10327008561, 14404843041, 18699810337, 23211909921, 27793183521, 32369910561, 36349563681,
  40926290721, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793183506, 32369910546,
  36349563666, 40926290706, 45507564306, 0, 0, 0, 18699810339, 24319058451, 27793183779,
  32369885715, 36349563939, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32369881380, 36345360676, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 40926057381, 45507551541, 0, 0, 0,
  0, 0, 0, 32374075686, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36948873831, 41390589287, 44343388551, 0,
  0, 0, 0, 0, 0, 0, 0, 41426167416, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44343388041, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 0,
  0, 0, 2841985585, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2841981220
]⟩

private def group28_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19009660537623, group28_pathWords29, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group28_pathWords29.checked 19009660537623 = true from checked_of_cells (cells := group28_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w632, some w1, some w241, none, some w231, some w59, some w1457, some w1380, some w11, none, none,
  none, some w240, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, some w219, none, some w0, none, none, none, none, some w125, some w109,
  some w145, some w1039, some w122, some w801, none, none, none, none, none, some w4, none, some w68,
  none, some w18, none, none, none, none, none, none, some w225, none, none, none,
  none, none, none, none, none, none, none, some w331, none, some w3447, none, none,
  none, none, none, none, none, none, some w567, none, none, none, none, none,
  none, none, none, none, none, some w909, none, none, none, none, none, none,
  none, none, none, none, none, some w12756, some w213, some w6444, some w2492, some w987, some w3161, some w188,
  some w353, some w41, none, none, some w17, some w3823, some w2491, none, some w3160, none, some w363, none,
  none, none, none, some w12779, none, some w2749, some w297, some w11419, some w16, some w176, none, none,
  none, none, some w4772, some w22, some w7359, some w3845, some w1325, some w165, none, none, none, none,
  none, some w146, some w2078, some w1819, some w160, some w897, none, none, none, none, none, none,
  some w12947, some w3406, none, none, none, none, none, none, none, none, none, some w13046,
  some w3168, some w29483, none, none, none, none, none, none, none, none, some w11532, some w2990,
  none, none, none, none, none, none, none, none, none, some w13198, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w17270,
  none, none, none, none, some w2017, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6416
]
private def group28_pathWords30 : PathTable 10 := ⟨#[
  0, 156138763825, 251665994785, 299196965665, 0, 444690940465, 517983327265, 581593023025, 654818563105,
  728121033265, 0, 0, 0, 299196965650, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  581593022995, 0, 728121033235, 0, 0, 0, 0, 389104939300, 444690797140,
  517985415460, 581592879700, 654820651300, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517985280310, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591183090535, 0, 709778172295, 0, 0,
  0, 0, 0, 0, 0, 0, 662836426360, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 709778171785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10109875761, 15729124641, 18699810353, 24319058721, 27793183777, 32374088481, 36946990113,
  40926290721, 45507564577, 0, 0, 15729124674, 18699810354, 24319058706, 0, 32374088466,
  0, 40926290706, 0, 0, 0, 0, 17811736419, 0, 27793183251,
  32369885715, 36349563411, 40926265875, 45507564051, 0, 0, 0, 0, 24319058724,
  27793174820, 32374088484, 36949078308, 40926290724, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32369742405, 36349554981, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32374071606, 36948943158, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36948808551, 41427276647, 44326676871, 0,
  0, 0, 0, 0, 0, 0, 0, 41425122936, 44361135736,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44326676361, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1168728865, 0, 0, 0,
  0, 2587251745, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2589339940
]⟩

private def group28_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19009660539543, group28_pathWords30, 3, [0, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group28_pathWords30.checked 19009660539543 = true from checked_of_cells (cells := group28_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w632, some w1, some w241, none, some w100, some w59, some w990, some w1380, some w542, none, none,
  none, some w240, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, some w219, none, some w0, none, none, none, none, some w125, some w852,
  some w145, some w4411, some w122, some w67, none, none, none, none, none, some w4, none, some w68,
  none, some w18, none, none, none, none, none, none, some w225, none, none, none,
  none, none, none, none, none, none, none, some w331, none, some w3447, none, none,
  none, none, none, none, none, none, some w567, none, none, none, none, none,
  none, none, none, none, none, some w909, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6444, some w2492, some w1601, some w3161, some w8541,
  some w353, some w141, none, none, some w17, some w3823, some w2491, some w1600, some w3160, some w8540, some w363, some w142,
  none, none, none, none, none, some w1321, some w297, some w11420, some w16, some w92, none, none,
  none, none, some w4772, some w22, some w1792, some w3845, some w162, some w165, none, none, none, none,
  none, some w87, some w2078, some w1188, some w160, some w475, none, none, none, none, none, none,
  some w5008, some w3406, none, none, none, none, none, none, none, none, none, some w5022,
  some w3168, some w29495, none, none, none, none, none, none, none, none, some w5038, some w2990,
  none, none, none, none, none, none, none, none, none, some w5293, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w17270,
  none, none, none, none, some w772, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6416, some w2590,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25291
]
private def group28_pathWords31 : PathTable 10 := ⟨#[
  0, 156138763825, 251665994785, 299196965665, 0, 444690813985, 517983327265, 581592896545, 654818563105,
  728120906785, 0, 0, 0, 299196965650, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  581593022995, 0, 728121033235, 0, 0, 0, 0, 389104939300, 444690936100,
  517985415460, 581593018660, 654820651300, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517985280310, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591183090535, 0, 709778172295, 0, 0,
  0, 0, 0, 0, 0, 0, 662836426360, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 709778171785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18699810353, 24319058721, 27793183521, 32374088481, 36349563681,
  40926290721, 45507564321, 0, 0, 15729124674, 18699810354, 24319058706, 27793183506, 32374088466,
  36349563666, 40926290706, 45507564306, 0, 0, 0, 0, 0, 27793183779,
  32369885715, 36349563939, 40926265875, 45507564579, 0, 0, 0, 0, 24319058724,
  27793174820, 32369881380, 36949078308, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32369742405, 36349555269, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32374080054, 36948943158, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36948943719, 41427276647, 44361279879, 0,
  0, 0, 0, 0, 0, 0, 0, 41427285624, 44361135736,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44361279369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1168728865, 0, 0, 0,
  0, 2557891361, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2589339940, 2841981220, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2772570985
]⟩

private def group28_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19009660539671, group28_pathWords31, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group28_pathWords31.checked 19009660539671 = true from checked_of_cells (cells := group28_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w231, some w31107, some w1457, some w4423, some w11, none, none,
  none, some w2, some w136, none, some w31106, none, some w4422, none, none, none, none, none,
  some w5605, some w63, some w5895, some w219, none, some w0, none, none, none, none, some w7, none,
  some w513, none, some w122, none, none, none, none, none, none, some w4, some w211, some w68,
  some w5906, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w599, none, some w14, none, some w3983, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w10134, none, some w297, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w532, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4531, none,
  some w3509, none, some w12534, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w23787, none, some w24134, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4540
]
private def group28_pathWords32 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 444690940465, 517917221665, 581593023025, 654819304225,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 517917221650, 0,
  654819304210, 0, 0, 0, 0, 0, 389104943635, 444690940435, 517985419795,
  581593022995, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517918568740, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 581592879685, 654819070885, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124385, 0, 23211909921, 0, 32369910561, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 24319058979, 0,
  32369885715, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 31837065797, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 982930465, 0, 1416209185, 0, 1984275233,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1519796755,
  0, 2023113235, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1989816901
]⟩

private def group28_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19009660543511, group28_pathWords32, 2, [0, 2, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group28_pathWords32.checked 19009660543511 = true from checked_of_cells (cells := group28_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w990, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, some w219, none, some w0, none, none, none, none, some w7, some w852,
  some w513, some w4411, some w122, some w67, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w17998, some w18061, some w14910, some w14, some w1601, some w3983, some w8541,
  some w353, some w141, none, none, some w17, some w51, some w15, some w1600, some w4154, some w8540, some w363, some w142,
  none, none, none, some w18117, none, some w2886, some w297, some w2760, some w16, some w19159, none, none,
  none, none, some w73, some w22, some w1792, some w502, some w162, some w365, none, none, none, none,
  none, some w87, some w532, some w1188, none, some w5858, none, none, none, none, none, none,
  some w96, some w23, some w5027, some w1195, none, none, none, none, none, none, none, some w18696,
  some w35, some w1747, none, none, none, none, none, none, none, none, some w18836, some w13229,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, none, none, none, some w25318, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2590
]
private def group28_pathWords33 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 581592896545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  581593022995, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690936100,
  517918568740, 581593018660, 654820651300, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10613054001, 15660058401, 18583480097, 23211909921, 27793183521, 32369910561, 36349563681,
  40926290721, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793183506, 32369910546,
  36349563666, 40926290706, 45507564306, 0, 0, 0, 18699678227, 0, 27289743891,
  32369885715, 36949094931, 40926265875, 44402504211, 0, 0, 0, 0, 23211909924,
  27793174820, 32369881380, 36345360676, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 0, 43774347621, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40921807446, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36882231591, 41390589287, 43793082759, 0,
  0, 0, 0, 0, 0, 0, 0, 40359891576, 45471699576,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 0,
  0, 0, 2775156513, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2841981220
]⟩

private def group28_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19009660601111, group28_pathWords33, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group28_pathWords33.checked 19009660601111 = true from checked_of_cells (cells := group28_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w231, some w2613, some w1457, some w1253, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w310,
  none, some w63, none, some w219, none, some w0, none, none, none, none, some w7, some w11682,
  some w513, some w97, some w122, some w2007, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w17998, some w18061, some w3822, some w14, some w987, some w3983, some w7368,
  some w353, some w41, none, none, some w17, some w51, some w15, none, some w4154, none, some w363, none,
  none, none, none, some w18117, some w2667, some w2886, some w297, some w2760, some w16, some w19159, none, none,
  none, none, some w73, some w22, some w9270, some w502, some w1325, some w4619, none, none, none, none,
  none, some w87, some w532, some w1188, some w6149, some w5858, none, none, none, none, none, none,
  some w96, some w23, some w5027, none, none, none, none, none, none, none, none, some w18696,
  some w35, some w1747, none, none, none, none, none, none, none, none, some w18836, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w10027
]
private def group28_pathWords34 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690940465, 517915040305, 581593023025, 654817122865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 299196965395, 0, 444690940435, 0,
  581593022995, 0, 728121033235, 0, 0, 0, 0, 371390558500, 453238667860,
  517918568740, 591146415700, 654820651300, 700389561940, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10613054001, 15660058401, 18699810337, 23211909921, 27793183777, 32369910561, 36349563937,
  40926290721, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32369910546,
  0, 40926290706, 0, 0, 0, 0, 18699678227, 24319058451, 27289743891,
  32369885715, 36949094931, 40926265875, 44402504211, 0, 0, 0, 0, 23211909924,
  27793174820, 32369910564, 36345360676, 40926290724, 43796436564, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 40926057381, 43774347621, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40921807446, 0, 0, 0,
  0, 0, 0, 0, 0, 36882231591, 41390589287, 43793082759, 0,
  0, 0, 0, 0, 0, 0, 0, 40359891576, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2522493220
]⟩

private def group28_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19009660602903, group28_pathWords34, 3, [0, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group28_pathWords34.checked 19009660602903 = true from checked_of_cells (cells := group28_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1604, some w231, some w4849, some w1457, some w4858, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w1391,
  none, some w63, none, some w219, none, some w0, none, none, none, none, some w7, some w109,
  some w513, some w1039, some w122, none, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w18118, some w14, some w987, some w3983, some w7368,
  some w353, some w41, none, none, some w17, some w51, some w15, none, some w4154, none, some w363, none,
  none, none, none, some w26221, some w18240, some w2749, some w297, some w11419, some w16, some w176, none, none,
  none, none, some w73, some w22, some w9270, some w502, some w1325, some w326, none, none, none, none,
  none, some w146, some w532, some w1819, some w282, none, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, some w3855, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w10027
]
private def group28_pathWords35 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361456114225, 444690940465, 509358660145, 581593023025, 646260742705,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 299194876435, 0, 444690940435, 0,
  581593022995, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517918568740, 581592879700, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18699679777, 23211909921, 27793183777, 32369910561, 36349563937,
  40926290721, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32369910546,
  0, 40926290706, 0, 0, 0, 0, 18699679779, 24316969491, 27793183251,
  32369885715, 36349563411, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32369910564, 36345360676, 40926290724, 43774408276, 0, 0, 0, 0,
  0, 27793174821, 31837065797, 36349554981, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774208391, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2522493220
]⟩

private def group28_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19009664729751, group28_pathWords35, 3, [0, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group28_pathWords35.checked 19009664729751 = true from checked_of_cells (cells := group28_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w2607, some w1, some w1206, none, some w100, some w646, some w990, some w38, some w3889, none, none,
  none, some w1205, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, some w219, none, some w0, none, none, none, none, some w571, some w852,
  some w384, some w4411, some w210, some w67, none, none, none, none, none, some w4, none, some w68,
  none, some w194, none, none, none, none, none, none, some w5, none, some w690, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w2097, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w26222, some w26591, some w1601, some w4342, some w8541,
  some w4007, some w141, none, none, some w17, some w26223, some w26590, some w1600, some w4785, some w8540, some w4819, some w142,
  none, none, none, none, none, some w1321, some w297, some w11420, some w16, some w92, none, none,
  none, none, some w26592, some w5252, some w1792, some w502, some w162, some w5586, none, none, none, none,
  none, some w87, some w2497, some w1188, some w2503, some w3860, none, none, none, none, none, none,
  some w96, some w23, some w7409, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w2257,
  none, none, none, none, none, none, none, none, none, some w29497, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w772, some w6077, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w10028, some w2590,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2530
]
private def group28_pathWords36 : PathTable 10 := ⟨#[
  0, 156138633265, 251665994785, 299194876705, 0, 444690813985, 516379005985, 581592896545, 662372242465,
  727586133025, 0, 0, 0, 299194876690, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  581593022995, 0, 728121033235, 0, 0, 0, 0, 389071515940, 444690936100,
  508326064420, 581593018660, 662875681060, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 727586116165, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662836426870, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 709778179945,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18699679793, 24316969761, 27793183521, 31770379041, 36349563681,
  41429730081, 45507564321, 0, 0, 15729124674, 18699679794, 24316969746, 27793183506, 31770379026,
  36349563666, 41429730066, 45507564306, 0, 0, 0, 0, 0, 27793183779,
  32369885715, 36349563939, 40926265875, 45507564579, 0, 0, 0, 0, 24316969764,
  27289727268, 32369881380, 36345360676, 40926261540, 44400390436, 0, 0, 0, 0,
  0, 27793175109, 31834968645, 36349555269, 40391348805, 45474132549, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41427286134, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45471768888,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44361287529, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891361, 2775024417, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2524459300, 2841981220, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883625
]⟩

private def group28_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19009668924183, group28_pathWords36, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group28_pathWords36.checked 19009668924183 = true from checked_of_cells (cells := group28_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, some w19578, some w1457, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, some w19577, some w219, none, some w0, none, none, none, none, some w7, none,
  some w513, none, some w122, none, none, none, none, none, none, some w4, some w2087, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w987, some w3983, some w7368,
  some w353, some w41, none, none, some w17, some w349, some w15, none, some w4154, none, some w363, none,
  none, none, none, none, none, some w3275, some w297, some w18574, some w16, some w392, none, none,
  none, none, some w510, some w22, some w3278, some w502, some w3543, none, none, none, none, none,
  none, some w671, some w532, some w4587, none, none, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, some w6398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3807
]
private def group28_pathWords37 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 517168513585, 581593023025, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 517168513555,
  581593022995, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517918568740, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 517168370245, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27793183777, 32369910561, 36349563937,
  40926290721, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 32369910546,
  0, 40926290706, 0, 0, 0, 0, 0, 0, 28079112723,
  32369885715, 36132176403, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 32318828836, 36345360676, 40908763428, 0, 0, 0, 0, 0,
  0, 28078969413, 31837065797, 36132033093, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 2019926817,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1985622308
]⟩

private def group28_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19009727644183, group28_pathWords37, 3, [0, 3, 6]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group28_pathWords37.checked 19009727644183 = true from checked_of_cells (cells := group28_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w990, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, some w219, none, some w0, none, none, none, none, some w7, some w852,
  some w513, some w4411, some w122, some w67, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4135, some w4562, some w291, some w14, some w1601, some w3983, some w8541,
  some w353, some w141, none, none, some w17, some w51, some w15, some w1600, some w4154, some w8540, some w363, some w142,
  none, none, none, some w134, none, some w1321, some w297, some w3404, some w16, some w3070, none, none,
  none, none, some w73, some w22, some w1792, some w502, some w162, some w365, none, none, none, none,
  none, some w87, some w532, some w1188, none, some w588, none, none, none, none, none, none,
  some w96, some w23, none, some w13199, none, none, none, none, none, none, none, some w115,
  some w35, some w1747, none, none, none, none, none, none, none, none, some w140, some w1485,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, none, none, none, some w7288, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2590
]
private def group28_pathWords38 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 581592896545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  581593022995, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690936100,
  517918568740, 581593018660, 654820651300, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147827761, 15659927841, 18630611505, 23211909921, 27793183521, 32369910561, 36349563681,
  40926290721, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793183506, 32369910546,
  36349563666, 40926290706, 45507564306, 0, 0, 0, 18630611475, 0, 27793183779,
  32369885715, 36345385491, 40926265875, 44400415251, 0, 0, 0, 0, 23211909924,
  27793174820, 32369881380, 36345360676, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 44343400566, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793082759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 0,
  0, 0, 2775025953, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2841981220
]⟩

private def group28_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19010197406487, group28_pathWords38, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group28_pathWords38.checked 19010197406487 = true from checked_of_cells (cells := group28_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1604, some w231, some w4849, some w1457, some w4858, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w1391,
  none, some w63, none, some w219, none, some w0, none, none, none, none, some w7, some w2157,
  some w513, some w15635, some w122, some w135, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4135, some w4562, some w18118, some w14, some w987, some w3983, some w7368,
  some w353, some w41, none, none, some w17, some w51, some w15, none, some w4154, none, some w363, none,
  none, none, none, some w134, some w18240, some w1321, some w297, some w3404, some w16, some w3070, none, none,
  none, none, some w73, some w22, some w9270, some w502, some w1325, some w326, none, none, none, none,
  none, some w87, some w532, some w1188, some w282, some w588, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1747, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w10027
]
private def group28_pathWords39 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361456114225, 444690940465, 509358660145, 581593023025, 646260742705,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 299194876435, 0, 444690940435, 0,
  581593022995, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444682287700,
  517918568740, 581584370260, 654820651300, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147827761, 15659927841, 18699679777, 23211909921, 27793183777, 32369910561, 36349563937,
  40926290721, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32369910546,
  0, 40926290706, 0, 0, 0, 0, 18630611475, 24316969491, 27793183779,
  32369885715, 36345385491, 40926265875, 44400415251, 0, 0, 0, 0, 23211909924,
  27793174820, 32369910564, 36345360676, 40926290724, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 41390606181, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793082759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2522493220
]⟩

private def group28_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19010201600535, group28_pathWords39, 3, [0, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group28_pathWords39.checked 19010201600535 = true from checked_of_cells (cells := group28_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, none, some w1457, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, some w219, none, some w0, none, none, none, none, some w7, some w1983,
  some w513, some w11708, some w122, none, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w3571, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w2748, some w3983, some w27796,
  some w353, some w41, none, none, some w17, some w51, some w15, some w2807, some w4154, some w27795, some w363, none,
  none, none, none, some w522, none, some w368, some w297, some w4159, some w16, some w176, none, none,
  none, none, some w73, some w22, some w27256, some w502, some w1325, none, none, none, none, none,
  none, some w146, some w532, some w1819, none, none, none, none, none, none, none, none,
  some w159, some w23, none, some w3170, none, none, none, none, none, none, none, some w200,
  some w35, some w6168, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4531, none,
  none, none, none, some w2659, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1223,
  none, some w4321, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1581
]
private def group28_pathWords40 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 0, 581593023025, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  581593022995, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444686020900,
  517918568740, 581588103460, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386219640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27792876321, 32369910561, 36349256481,
  40926290721, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27792876306, 32369910546,
  36349256466, 40926290706, 0, 0, 0, 0, 17807411619, 0, 27792851475,
  32369885715, 36349231635, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 31832289572, 36345360676, 40926290724, 0, 0, 0, 0, 0,
  0, 27793174821, 31837065797, 36349554981, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 43774220406, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774138727, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 982930465, 0, 0, 0, 0,
  2271585057, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271560211, 0, 2841985555, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735887992
]⟩

private def group28_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19013955502743, group28_pathWords40, 3, [0, 2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group28_pathWords40.checked 19013955502743 = true from checked_of_cells (cells := group28_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w231, none, some w19675, some w3720, some w11, none, none,
  some w26, some w2, some w285, some w788, none, some w19674, some w3719, some w50, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w27, none,
  none, some w7468, some w550, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w987, some w1466, some w3993,
  some w353, some w41, none, none, some w1740, some w377, some w15, some w1343, some w1920, some w3992, some w363, some w88,
  none, none, none, none, none, some w4337, some w424, some w362, some w16, some w381, none, none,
  none, none, some w1900, some w82, none, some w997, some w7936, none, none, none, none, none,
  none, some w2019, some w86, some w1978, none, none, none, none, none, none, none, none,
  some w2121, some w90, none, none, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, some w4314, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6857
]
private def group28_pathWords41 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690940465, 0, 590396142145, 654820651585,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 444690940210, 0, 590396141890,
  654820651330, 728121033010, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 590396142100, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27793183777, 32374080049, 36899758881,
  40926290721, 45507564577, 0, 0, 15728006162, 18630681362, 23211909906, 27793183762, 32374079794,
  36899758866, 40926290706, 45507564562, 0, 0, 0, 0, 0, 27810677267,
  32374080019, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212995092,
  27793175060, 0, 36345360916, 40640328212, 0, 0, 0, 0, 0,
  0, 27810537797, 32373940549, 36400472389, 0, 0, 0, 0, 0,
  0, 0, 0, 32651744342, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 2271585042, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309166166
]⟩

private def group28_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19018250469919, group28_pathWords41, 3, [1, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group28_pathWords41.checked 19018250469919 = true from checked_of_cells (cells := group28_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w852,
  none, some w2912, some w122, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w1601, some w281, some w3993,
  some w353, some w141, none, none, some w17, some w377, some w15, some w1600, none, some w3992, some w363, some w142,
  none, none, none, some w522, none, some w4337, some w424, some w362, some w16, some w381, none, none,
  none, none, some w553, some w12881, some w2021, some w2500, some w162, some w2507, none, none, none, none,
  none, some w146, some w21, some w649, none, none, none, none, none, none, none, none,
  some w159, some w3666, none, none, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1476, some w12600, some w8457,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w5500, some w1581, none, none, none, none, none, none, none, none,
  none, some w10059
]
private def group28_pathWords42 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690936100,
  0, 590396141860, 654820651300, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27793183521, 32373953569, 36899758881,
  40926290721, 45507564321, 0, 0, 15729124674, 18630681362, 23211909906, 27793183506, 0,
  36899758866, 40926290706, 45507564306, 0, 0, 0, 17807411619, 0, 27810677267,
  32374080019, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27810672932, 32374075684, 36899729700, 40926261540, 45489664292, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36400468549, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36400468566, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271555876, 2539991332, 2843104036, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586990200,
  2735887992, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735887993
]⟩

private def group28_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19018250470295, group28_pathWords42, 3, [3, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group28_pathWords42.checked 19018250470295 = true from checked_of_cells (cells := group28_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w632, some w1, some w241, none, some w231, some w59, some w1424, some w1380, some w11, none, none,
  none, some w240, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w125, some w109,
  some w145, some w13378, some w122, some w801, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w225, some w13377, none, none,
  none, none, none, none, none, none, none, some w331, none, none, none, none,
  none, none, none, none, none, none, some w567, some w15731, none, none, none, none,
  none, none, none, none, none, some w909, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14935, none, none, none, some w18644,
  some w353, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3845, some w5023, some w165, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w11532, some w2990,
  none, none, none, none, none, none, none, none, none, some w15416, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w17271,
  none, none, none, some w17583, some w14681, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4752, some w6416, some w4760,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24883, some w25285, none, none, none, none, none, none, none, none,
  none, some w25286
]
private def group28_pathWords43 : PathTable 10 := ⟨#[
  0, 156138763825, 251665994785, 299196965665, 0, 444690940465, 517983327265, 582407836705, 654818563105,
  728121033265, 0, 0, 0, 299196965650, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 389104939300, 444690797140,
  517985415460, 582409924900, 654820651300, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517985280310, 582409789750, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591183090535, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662836426360, 709778171800, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 709778171785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18699739937, 0, 0, 0, 36400620321,
  40926290721, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 36949078308, 40640327972, 45507555620, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41425122936, 44361135736,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44361135737, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1168733745, 0, 0, 0,
  2309317409, 2540020513, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2306224420, 2589339940, 2843095332, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2589079160,
  2770417272, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2770417273
]⟩

private def group28_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19018250474135, group28_pathWords43, 2, [0, 3, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group28_pathWords43.checked 19018250474135 = true from checked_of_cells (cells := group28_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w632, some w1, some w241, none, some w100, some w59, some w1424, some w1380, some w542, none, none,
  none, some w240, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w125, some w852,
  some w145, some w13378, some w122, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w225, some w13377, none, none,
  none, none, none, none, none, none, none, some w331, none, none, none, none,
  none, none, none, none, none, none, some w567, some w15731, none, none, none, none,
  none, none, none, none, none, some w909, none, none, none, none, none, none,
  none, none, none, none, none, some w17978, some w488, some w14935, some w2492, some w1601, some w3161, some w18644,
  some w353, some w141, none, none, some w17, some w18119, some w2491, some w1600, some w3160, some w27842, some w363, some w142,
  none, none, none, none, none, some w4337, some w424, some w362, some w16, some w381, none, none,
  none, none, some w18241, some w12881, some w2021, some w2500, some w162, some w2507, none, none, none, none,
  none, some w638, some w21, some w1691, some w160, some w1950, none, none, none, none, none, none,
  some w18533, some w3406, none, none, none, none, none, none, none, none, none, some w5022,
  some w3168, none, none, none, none, none, none, none, none, none, some w5038, some w2990,
  none, none, none, none, none, none, none, none, none, some w15416, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w17271,
  none, none, none, none, some w772, some w3134, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w12600, some w4760,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25296
]
private def group28_pathWords44 : PathTable 10 := ⟨#[
  0, 156138763825, 251665994785, 299196965665, 0, 444690813985, 517983327265, 582407836705, 654818563105,
  728120906785, 0, 0, 0, 299196965650, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 389104939300, 444690936100,
  517985415460, 582409924900, 654820651300, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517985280310, 582409789750, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591183090535, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662836426360, 709778171800, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 709778171785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9758668337, 15728006177, 18699739937, 24319058721, 27793183521, 32374088481, 36400620321,
  40926290721, 45507564321, 0, 0, 15729124674, 18699739922, 24319058706, 27793183506, 32374088466,
  36400620306, 40926290706, 45507564306, 0, 0, 0, 0, 0, 27810677267,
  32374080019, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 24317931812,
  27810672932, 32374075684, 36899729700, 40926261540, 45489664292, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36899590725, 40926122565, 45489525317, 0, 0, 0,
  0, 0, 0, 32653975862, 36948943158, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36948943719, 41427276647, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41427285624, 44361135736,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44361135737, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1168733745, 0, 0, 0,
  0, 2557891361, 2843104033, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2539991332, 2843095332, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2772579961
]⟩

private def group28_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19018250474263, group28_pathWords44, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group28_pathWords44.checked 19018250474263 = true from checked_of_cells (cells := group28_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w852,
  none, some w2912, some w122, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w1601, some w281, some w3993,
  some w353, some w141, none, none, some w17, some w377, some w15, some w1600, none, some w3992, some w363, some w142,
  none, none, none, some w2286, none, some w4337, some w424, some w362, some w16, some w381, none, none,
  none, none, some w553, some w12881, some w2021, some w2500, some w162, some w2507, none, none, none, none,
  none, some w638, some w21, some w649, none, none, none, none, none, none, none, none,
  some w693, some w23, some w5027, some w1195, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1476, some w12600, some w8457,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24884, some w427, none, none, none, none, none, none, none, none,
  none, some w2382
]
private def group28_pathWords45 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690936100,
  0, 590396141860, 654820651300, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27793183521, 32373953569, 36899758881,
  40926290721, 45507564321, 0, 0, 15729124674, 18630681362, 23211909906, 27793183506, 0,
  36899758866, 40926290706, 45507564306, 0, 0, 0, 18699809299, 0, 27810677267,
  32374080019, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27810672932, 32374075684, 36899729700, 40926261540, 45489664292, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 0, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 40921807446, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271555876, 2539991332, 2843104036, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2589135480,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067641
]⟩

private def group28_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19018250535703, group28_pathWords45, 3, [3, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group28_pathWords45.checked 19018250535703 = true from checked_of_cells (cells := group28_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w852,
  none, some w2912, some w122, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w1601, some w281, some w3993,
  some w353, some w141, none, none, some w17, some w377, some w15, some w1600, none, some w3992, some w363, some w142,
  none, none, none, none, none, some w4337, some w424, some w362, some w16, some w381, none, none,
  none, none, some w553, some w12881, some w2021, some w2500, some w162, some w2507, none, none, none, none,
  none, some w638, some w21, some w649, none, none, none, none, none, none, none, none,
  some w693, some w23, some w1250, none, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1476, some w12600, some w25648,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w5499, some w2018, none, none, none, none, none, none, none, none,
  none, some w11175
]
private def group28_pathWords46 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690936100,
  0, 590396141860, 654820651300, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27793183521, 32373953569, 36899758881,
  40926290721, 45507564321, 0, 0, 15729124674, 18630681362, 23211909906, 27793183506, 0,
  36899758866, 40926290706, 45507564306, 0, 0, 0, 0, 0, 27810677267,
  32374080019, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27810672932, 32374075684, 36899729700, 40926261540, 45489664292, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 0, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 41390589302, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271555876, 2539991332, 2843029796, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586985848,
  2735883640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883641
]⟩

private def group28_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19018250994455, group28_pathWords46, 3, [3, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group28_pathWords46.checked 19018250994455 = true from checked_of_cells (cells := group28_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w632, some w15511, some w241, none, some w231, none, some w19643, none, some w3449, none, none,
  none, some w240, none, none, none, none, none, some w3448, none, none, none, none,
  none, some w63, none, some w945, none, some w0, none, none, none, none, some w125, none,
  some w145, some w13378, none, none, none, none, none, none, none, none, none, some w5075,
  none, some w18, none, none, none, none, none, none, some w225, some w13377, none, none,
  none, none, none, none, none, none, none, some w331, none, some w1803, none, none,
  none, none, none, none, none, none, some w567, some w32680, none, none, none, none,
  none, none, none, none, none, some w909, none, none, none, none, none, none,
  none, none, none, none, none, some w17978, some w25987, some w14935, some w1597, some w987, some w1444, some w9295,
  some w79, some w29506, none, none, some w14884, some w18119, some w1616, none, some w1465, some w9294, none, some w29505,
  none, none, none, none, some w280, some w4337, some w424, some w362, some w16, some w381, none, none,
  none, none, some w18241, none, some w27468, some w3845, none, some w165, none, none, none, none,
  none, none, some w18485, some w1691, some w160, some w1950, none, none, none, none, none, none,
  some w18533, some w3406, none, none, none, none, none, none, none, none, none, some w5022,
  some w3168, some w29510, none, none, none, none, none, none, none, none, some w5038, some w2990,
  none, none, none, none, none, none, none, none, none, some w15416, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23418, none,
  none, none, none, some w3262, none, some w1993, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1223,
  none, some w7830, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25295
]
private def group28_pathWords47 : PathTable 10 := ⟨#[
  0, 156138763825, 233951613985, 299196965665, 0, 444690940465, 0, 581526176305, 0,
  709903213345, 0, 0, 0, 299196965650, 0, 0, 0, 0,
  0, 709903213330, 0, 0, 0, 0, 0, 444690940435, 0,
  581526176275, 0, 728121033235, 0, 0, 0, 0, 389104939300, 0,
  517985415460, 582409924900, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 581482727845, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517985280310, 582409789750, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591183090535, 0, 710331746695, 0, 0,
  0, 0, 0, 0, 0, 0, 662836426360, 710331746680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 709778171785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9758668337, 14623069217, 18699739937, 22708445985, 27793183777, 32367797025, 36394328865,
  40926265905, 44368880417, 0, 0, 14621975874, 18699739922, 22708445970, 0, 32367797010,
  36394328850, 0, 44368880402, 0, 0, 0, 0, 23211885075, 27810677267,
  32374080019, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 24317931812,
  0, 32654111012, 36949078308, 0, 45507555620, 0, 0, 0, 0,
  0, 0, 32367580005, 36899590725, 40926122565, 45489525317, 0, 0, 0,
  0, 0, 0, 32653975862, 36948943158, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36948943719, 41427276647, 44395809159, 0,
  0, 0, 0, 0, 0, 0, 0, 41427285624, 44361135736,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44361135737, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 913871905, 0, 0, 0, 0,
  2303025953, 0, 2839896865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271560211, 0, 2843104291, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2772579960
]⟩

private def group28_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18745520050711, group28_pathWords47, 3, [0, 2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group28_pathWords47.checked 18745520050711 = true from checked_of_cells (cells := group28_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w1677, some w1, some w517, none, some w602, none, some w70, none, some w11, none, none,
  none, some w516, none, some w601, none, some w69, none, none, none, none, none, none,
  none, some w63, none, some w945, none, some w0, none, none, none, none, some w7, some w155,
  none, some w2912, some w122, none, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, some w173, none, some w2230,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w488, none, none, some w15047, none, some w15192,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w4337, none, some w362, none, some w381, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w23, none, some w4013, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w37,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17230, none,
  none, some w1917, none, some w10018, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23837, none, some w1223,
  none, some w17920, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140, none, some w25114, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2018
]
private def group28_pathWords48 : PathTable 10 := ⟨#[
  0, 157176715825, 251665994785, 315804197665, 0, 444684673825, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 315804197650, 0, 444684673810, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  581526176275, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 590396141860, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 700386477910, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15728006177, 0, 0, 27804410657, 0, 36394345249,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 27810677267,
  0, 36899734035, 0, 45489668627, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946650198, 0, 43793352534, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 982996001, 0, 0, 1699324705, 0,
  2303042337, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1702445587, 0, 2271560211, 0, 2843034131, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262, 0, 2737084246, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883640
]⟩

private def group28_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19020398477847, group28_pathWords48, 2, [0, 2, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group28_pathWords48.checked 19020398477847 = true from checked_of_cells (cells := group28_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w2351, some w1, some w2086, none, some w19515, some w3429, some w19626, none, some w11, none, none,
  none, some w2085, none, none, none, none, none, none, none, none, none, none,
  none, some w19514, some w2690, some w19625, none, some w0, none, none, none, none, some w2609, none,
  some w19606, some w2912, some w122, none, none, none, none, none, none, some w2610, some w198, some w2773,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w3324, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w2566, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w4142, some w18375, some w15136, some w3993,
  some w353, some w41, none, none, some w17, some w377, some w4141, none, some w15135, some w3992, some w363, none,
  none, none, none, none, none, some w4337, some w4156, some w362, some w16, some w381, none, none,
  none, none, some w553, some w4999, some w3278, some w502, some w5023, none, none, none, none, none,
  none, some w638, some w21, some w649, none, none, none, none, none, none, none, none,
  some w693, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9968,
  none, none, none, some w2659, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14621
]
private def group28_pathWords49 : PathTable 10 := ⟨#[
  0, 156070550065, 251665994785, 298105545505, 0, 448717472305, 509115449905, 577566491185, 0,
  728121033265, 0, 0, 0, 298105545490, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 448717472275, 509115449875,
  577566491155, 0, 728121033235, 0, 0, 0, 0, 371642216740, 0,
  521945100580, 590396141860, 654820651300, 0, 0, 0, 0, 0, 0,
  448717328965, 509115306565, 577566347845, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386207895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23227638561, 28044842017, 32621568801, 36899758881,
  40926290721, 45507564577, 0, 0, 15729124674, 18630681362, 23227638546, 0, 32621568786,
  36899758866, 40926290706, 0, 0, 0, 0, 0, 0, 27810677267,
  32621543955, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  28044833060, 32318828836, 36345360676, 40640327972, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 0, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164417585, 0, 0, 0,
  2271585057, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2254057764
]⟩

private def group28_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19018317578775, group28_pathWords49, 3, [0, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group28_pathWords49.checked 19018317578775 = true from checked_of_cells (cells := group28_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, none, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w1983,
  none, some w2912, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w2748, some w1466, some w3993,
  some w353, some w41, none, none, some w17, some w377, some w15, some w2807, none, some w3992, some w363, none,
  none, none, none, some w522, none, some w368, some w424, some w362, some w16, some w381, none, none,
  none, none, some w553, some w12880, some w4350, some w502, some w5023, none, none, none, none, none,
  none, some w146, some w21, some w649, none, none, none, none, none, none, none, none,
  some w159, some w3666, none, some w3170, none, none, none, none, none, none, none, some w200,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23461, none,
  none, some w14561, none, none, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12529, none, none,
  none, some w17924, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w10065
]
private def group28_pathWords50 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 0, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444686020900,
  0, 590396141860, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27792876321, 32374080049, 36899758881,
  40926290721, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 27792876306, 0,
  36899758866, 40926290706, 0, 0, 0, 0, 17807411619, 0, 27792851475,
  32374080019, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27805757732, 32369160484, 36345360676, 40640327972, 0, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36400468549, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36400468566, 0, 43774220406, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983000353, 0, 0, 1737859873, 0,
  0, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1737835027, 0, 0, 0, 2843103763, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2737150070
]⟩

private def group28_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19022545437335, group28_pathWords50, 3, [0, 2, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group28_pathWords50.checked 19022545437335 = true from checked_of_cells (cells := group28_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w852,
  none, some w2912, some w122, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w1601, some w281, some w3993,
  some w353, some w141, none, none, some w17, some w377, some w15, some w1600, none, some w3992, some w363, some w142,
  none, none, none, none, none, some w368, some w424, some w362, some w16, some w381, none, none,
  none, none, some w553, some w3272, some w2021, some w2500, some w162, some w2507, none, none, none, none,
  none, some w638, some w21, some w649, none, none, none, none, none, none, none, none,
  some w693, some w23, none, some w1377, none, none, none, none, none, none, none, some w115,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17387, none, some w1476, none, some w8457,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140, none, some w17785, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group28_pathWords51 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690936100,
  0, 590396141860, 654820651300, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27793183521, 32373953569, 36899758881,
  40926290721, 45507564321, 0, 0, 15729124674, 18630681362, 23211909906, 27793183506, 0,
  36899758866, 40926290706, 45507564306, 0, 0, 0, 0, 0, 27792851475,
  32374080019, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27792847140, 32374075684, 36899729700, 40926261540, 45489664292, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 0, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737830692, 0, 2271555876, 0, 2843104036, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262, 0, 2737068406, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group28_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19022545437463, group28_pathWords51, 3, [3, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group28_pathWords51.checked 19022545437463 = true from checked_of_cells (cells := group28_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, none, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w1983,
  none, some w2912, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w2748, some w1466, some w3993,
  some w353, some w41, none, none, some w17, some w377, some w15, some w2807, none, some w3992, some w363, none,
  none, none, none, some w2286, none, some w368, some w424, some w362, some w16, some w381, none, none,
  none, none, some w553, some w12880, some w4350, some w502, some w5023, some w7417, none, none, none, none,
  none, some w638, some w21, some w649, none, none, none, none, none, none, none, none,
  some w693, some w23, some w5027, some w6171, none, none, none, none, none, none, none, some w115,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, some w12458, none,
  none, some w14561, none, none, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12529, none, none,
  none, some w9176, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2206
]
private def group28_pathWords52 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 0, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444686020900,
  0, 590396141860, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27792876321, 32374080049, 36899758881,
  40926290721, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 27792876306, 0,
  36899758866, 40926290706, 0, 0, 0, 0, 18699809299, 0, 27792851475,
  32374080019, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27805757732, 32369160484, 36345360676, 40640327972, 43774347604, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 0, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 40921807446, 43774347606, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 982869793, 0, 0, 1737859873, 0,
  0, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1737835027, 0, 0, 0, 2841014803, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844206166
]⟩

private def group28_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19022545502743, group28_pathWords52, 3, [0, 2, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group28_pathWords52.checked 19022545502743 = true from checked_of_cells (cells := group28_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, none, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w1983,
  none, some w2912, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w2748, some w1466, some w3993,
  some w353, some w41, none, none, some w17, some w377, some w15, some w2807, none, some w3992, some w363, none,
  none, none, none, none, none, some w368, some w424, some w362, some w16, some w381, none, none,
  none, none, some w553, some w12880, some w4350, some w502, some w5023, none, none, none, none, none,
  none, some w638, some w21, some w649, none, none, none, none, none, none, none, none,
  some w693, some w23, some w1250, some w1377, none, none, none, none, none, none, none, some w286,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17230, none,
  none, some w14561, none, none, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12529, none, none,
  none, some w17920, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3960
]
private def group28_pathWords53 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 0, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444686020900,
  0, 590396141860, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27792876321, 32374080049, 36899758881,
  40926290721, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 27792876306, 0,
  36899758866, 40926290706, 0, 0, 0, 0, 0, 0, 27792851475,
  32374080019, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27805757732, 32369160484, 36345360676, 40640327972, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 0, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 41390589302, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 982996001, 0, 0, 1737859873, 0,
  0, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1737835027, 0, 0, 0, 2843034131, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2735883638
]⟩

private def group28_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19022545961495, group28_pathWords53, 3, [0, 2, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group28_pathWords53.checked 19022545961495 = true from checked_of_cells (cells := group28_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w1677, some w1, some w517, none, some w602, none, some w70, none, some w11, none, none,
  none, some w516, none, some w601, none, some w69, none, none, none, none, none, none,
  none, some w63, none, some w945, none, some w0, none, none, none, none, some w7, some w1983,
  none, some w2912, some w122, none, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, some w173, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w2404, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w25812, some w488, some w18151, some w14, some w15047, some w4347, some w15192,
  some w353, some w41, none, none, some w17, some w18150, some w15, some w18363, some w4346, some w18642, some w363, none,
  none, none, none, none, some w280, some w368, some w424, some w362, some w16, some w381, none, none,
  none, none, some w553, some w12880, some w4350, some w502, some w5023, none, none, none, none, none,
  none, some w638, some w21, some w649, none, some w1168, none, none, none, none, none, none,
  some w693, some w23, none, some w918, none, none, none, none, none, none, none, some w115,
  some w35, some w5040, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12529, none, some w1223,
  none, some w7830, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140, none, some w11177, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group28_pathWords54 : PathTable 10 := ⟨#[
  0, 157176715825, 251665994785, 315804197665, 0, 444684673825, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 315804197650, 0, 444684673810, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  581526176275, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444686020900,
  0, 590396141860, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386465400, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9822427697, 15728006177, 19719889697, 23211909921, 27804410657, 32367813409, 36394345249,
  40926290721, 45507564577, 0, 0, 15729124674, 19719889682, 23211909906, 27804410642, 32367813394,
  36394345234, 40926290706, 0, 0, 0, 0, 0, 23211885075, 27792851475,
  32374080019, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27805757732, 32369160484, 36345360676, 40640327972, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774154087, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1737835027, 0, 2271560211, 0, 2843104291, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262, 0, 2735884630, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group28_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19024692920855, group28_pathWords54, 3, [2, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group28_pathWords54.checked 19024692920855 = true from checked_of_cells (cells := group28_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, some w730, some w788, none, none, some w8059, some w50, none, none, none, some w25,
  some w1589, some w731, none, none, some w13408, some w56, none, none, none, none, some w27, some w344,
  some w401, none, some w550, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w436, some w7310, some w15, some w1343, none, none, none, none,
  none, none, none, some w7851, some w111, some w1354, none, none, none, none, none, none,
  none, none, some w563, some w82, none, none, none, none, none, none, none, none,
  none, some w400, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2202, some w23486, some w23790, some w312,
  none, none, none, none, none, none, none, some w12460, some w17340, some w1385, none, none,
  none, none, none, none, none, none, some w17341, some w5211, none, none, none, none,
  none, none, none, none, none, some w12526
]
private def group28_pathWords55 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 444690940210, 0, 0,
  654816074290, 728121033010, 0, 0, 0, 298089816595, 361154255395, 444690940195, 0,
  0, 654816074275, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  517983049300, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15729124626, 18699810322, 23211909906, 27793183762, 0,
  0, 0, 0, 0, 0, 0, 18699810323, 23211909651, 27793183763,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175061, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070226, 1097304482, 1519941138, 1737073426,
  0, 0, 0, 0, 0, 0, 0, 1097304483, 1519941139,
  1737073171, 0, 0, 0, 0, 0, 0, 0, 0,
  1519941140, 1737073172, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073173
]⟩

private def group28_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19138509555279, group28_pathWords55, 2, [1, 2, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group28_pathWords55.checked 19138509555279 = true from checked_of_cells (cells := group28_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w13314, some w120, some w13355, none, some w4423, some w13, none, none,
  none, some w2, some w13313, some w119, some w13354, none, some w4422, some w12, none, none, none, some w25,
  some w744, none, none, none, some w15669, none, none, none, none, none, some w77, none,
  none, none, some w428, none, none, none, none, none, none, some w66, some w1405, none,
  some w19763, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2071, some w2439, some w340, some w14, some w7331, some w1260, some w13050,
  some w80, some w1275, none, none, some w183, some w359, some w15, some w4779, some w1259, some w13049, some w85, some w1349,
  none, none, none, some w1463, some w111, none, none, some w15178, some w1167, none, none, none,
  none, none, some w264, some w168, none, some w1584, some w2603, none, none, none, none, none,
  none, some w308, some w169, some w4161, some w18898, none, none, none, none, none, none, none,
  some w1847, some w174, none, none, none, none, none, none, none, none, none, some w1979,
  some w167, none, none, none, none, none, none, none, none, none, some w2171, some w161,
  none, none, none, none, none, none, none, none, none, some w2396, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3257, some w829, none,
  none, none, some w14723, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724, none, none, none, some w10042, none,
  none, none, none, none, none, none, none, none, some w11159
]
private def group28_pathWords56 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 389104943905, 444690940705, 517985420065, 0, 654819304225,
  728121033505, 0, 0, 0, 298089816850, 389104943890, 444690940690, 517985420050, 0,
  654819304210, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 654819303955, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 0, 654819136165, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157105, 14067210785, 18916942625, 23211909921, 27793183793, 32374080289, 36949082913,
  40926266145, 45507560225, 0, 0, 14049315234, 18916942610, 23211909906, 27793183794, 32374080274,
  36949082898, 40926266130, 45507560210, 0, 0, 0, 18916942355, 23211909651, 0,
  0, 36344013331, 40926290451, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36345356596, 40926290484, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945605733, 40926196389, 0, 0, 0, 0,
  0, 0, 0, 32373871430, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605735, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877880, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506755465, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1182308914, 1450744370, 0,
  0, 0, 2589344530, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372, 0, 0, 0, 2557893172, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2585867365
]⟩

private def group28_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19138509562407, group28_pathWords56, 3, [1, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group28_pathWords56.checked 19138509562407 = true from checked_of_cells (cells := group28_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, some w137, none, none, none, some w4423, none, none, none,
  some w26, some w2, some w136, some w788, some w15609, none, some w4422, some w50, none, none, none, some w25,
  some w744, some w731, some w19599, none, some w15669, some w56, none, none, none, none, some w27, none,
  none, none, some w550, none, none, none, none, none, none, some w31, some w833, none,
  some w31940, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w340, some w14, none, none, some w7907,
  some w353, none, none, none, some w1478, some w359, some w15, some w1343, some w15126, some w8532, some w363, some w88,
  none, none, none, some w1463, some w111, some w1354, some w18513, some w15178, some w1167, some w93, none, none,
  none, none, some w563, some w82, none, some w997, some w3066, none, none, none, none, none,
  none, some w675, some w86, some w2339, some w28599, none, none, none, none, none, none, none,
  some w1420, some w90, none, none, none, none, none, none, none, none, none, some w1645,
  some w113, none, none, none, none, none, none, none, none, none, some w1768, some w114,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, none, some w11049, none,
  some w1786, none, none, none, some w10041, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2736, none, none, none,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w7280
]
private def group28_pathWords57 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 362514326305, 0, 0, 0, 654819304225,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 444690940210, 517985419570, 0,
  654819304210, 728121033010, 0, 0, 0, 298089816595, 362514326035, 444690940195, 517985419555,
  0, 654819303955, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 0, 654819013285, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18916942625, 23211909921, 0, 0, 36344013601,
  40926290721, 0, 0, 0, 15729124370, 18916942610, 23211909906, 27793183762, 32374088722,
  36344013586, 40926290706, 45507564562, 0, 0, 0, 18916942355, 23211909651, 27793183763,
  32374088723, 36344013331, 40926290451, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 36345360916, 40926290452, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36946711653, 40926188197, 0, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572600, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983070273, 0, 1450744353, 0, 0,
  0, 2557893153, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1450744355,
  0, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2586973285
]⟩

private def group28_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19138509562383, group28_pathWords57, 3, [0, 2, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group28_pathWords57.checked 19138509562383 = true from checked_of_cells (cells := group28_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w788, none, none, some w228, some w50, none, none, none, some w25,
  none, some w731, none, none, some w227, some w56, none, none, none, none, some w27, some w344,
  none, some w311, some w550, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, none,
  some w353, none, none, none, some w436, some w8475, some w15, some w1343, some w1920, some w9328, some w363, some w88,
  none, none, none, some w8474, some w111, some w1354, some w2169, some w11454, some w1167, some w93, none, none,
  none, none, some w563, some w82, some w895, some w997, some w3066, none, none, none, none, none,
  none, some w400, some w86, some w958, none, none, none, none, none, none, none, none,
  some w479, some w90, some w10269, none, none, none, none, none, none, none, none, some w662,
  some w113, none, none, none, none, none, none, none, none, none, some w711, some w114,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9097, none, none, none, none,
  some w611, none, none, none, none, none, none, none, none, none, some w7807
]
private def group28_pathWords58 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 0, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 444690940195, 0,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 591147398740, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 0,
  40926290721, 0, 0, 0, 15729124626, 18699809074, 23211909906, 27793183762, 32374079794,
  36949094706, 40926290706, 45507564562, 0, 0, 0, 18699809059, 23211909651, 27793183763,
  32374079779, 36949094691, 40926290451, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373940564, 36345360916, 40926290452, 0, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36946712421, 0, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 40920885846, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1168738067, 0,
  0, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2585884244
]⟩

private def group28_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19138509587023, group28_pathWords58, 3, [2, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group28_pathWords58.checked 19138509587023 = true from checked_of_cells (cells := group28_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, some w730, some w788, none, none, some w8059, some w50, none, none, none, some w25,
  some w1589, some w731, none, none, some w13408, some w56, none, none, none, none, some w27, none,
  some w401, some w311, some w550, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, none,
  some w353, none, none, none, none, some w7310, some w15, some w1343, some w1920, some w9328, some w363, some w88,
  none, none, none, some w7851, some w111, some w1354, some w2169, some w11454, some w1167, some w93, none, none,
  none, none, some w563, some w82, some w2890, some w997, some w3066, none, none, none, none, none,
  none, some w675, some w86, some w958, some w18890, none, none, none, none, none, none, none,
  some w725, some w90, some w10269, none, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9097, none, none, none, none,
  some w611, none, none, none, none, none, none, none, none, none, some w6072
]
private def group28_pathWords59 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 444690940210, 0, 0,
  654816074290, 728121033010, 0, 0, 0, 298089816595, 361154255395, 444690940195, 0,
  0, 654816074275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 591147398740, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 0,
  40926290721, 0, 0, 0, 0, 18699810322, 23211909906, 27793183762, 32374079794,
  36949094706, 40926290706, 45507564562, 0, 0, 0, 18699810323, 23211909651, 27793183763,
  32374079779, 36949094691, 40926290451, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373872212, 36345360916, 40926290452, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36946712421, 40925999781, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 40920885846, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1168738067, 0,
  0, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2586973780
]⟩

private def group28_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19138509587983, group28_pathWords59, 3, [2, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group28_pathWords59.checked 19138509587983 = true from checked_of_cells (cells := group28_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w120, none, none, some w110, some w13, none, none,
  none, some w2, none, some w119, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w8679,
  none, some w426, some w428, some w1113, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w2248, some w14, some w2388, some w1260, some w2446,
  some w80, some w7996, none, none, some w183, some w2247, some w15, some w2495, some w1259, some w2543, some w85, some w204,
  none, none, none, some w158, some w111, some w2749, none, none, some w1167, some w176, none, none,
  none, none, some w264, some w168, some w18510, some w1584, some w1554, some w2175, none, none, none, none,
  none, some w146, some w169, some w1218, none, none, none, none, none, none, none, none,
  some w159, some w174, some w9342, some w1003, none, none, none, none, none, none, none, some w200,
  some w167, none, none, none, none, none, none, none, none, none, some w234, some w161,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2140,
  none, some w149, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1841
]
private def group28_pathWords60 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690940705, 0, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 444690940690, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690932020,
  0, 591129704020, 654820647220, 728121024820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18699809569, 23211909921, 27289744161, 32374080289, 36949095201,
  40926266145, 45507364129, 0, 0, 14049315234, 18699809554, 23211909906, 27289744146, 32374080274,
  36949095186, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27793183251,
  0, 0, 40926290451, 45507564051, 0, 0, 0, 0, 23211909684,
  27793170740, 32374071604, 36345356596, 40926257460, 45507564084, 0, 0, 0, 0,
  0, 27793174821, 32373871429, 36945606501, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36945605718, 40922851926, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164392993, 0, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073204
]⟩

private def group28_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19138509685415, group28_pathWords60, 3, [0, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group28_pathWords60.checked 19138509685415 = true from checked_of_cells (cells := group28_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w983, some w2453, some w3, some w823, some w120, some w431, some w19703, none, some w13, none, none,
  none, some w2, none, some w119, none, none, none, some w12, none, none, none, some w310,
  none, none, none, none, none, none, none, none, none, none, some w916, some w19445,
  some w1011, none, some w15667, some w705, none, none, none, none, none, none, none, none,
  none, some w154, none, none, none, none, none, none, some w251, none, none, none,
  none, none, none, none, none, none, none, some w403, none, none, none, none,
  none, none, none, none, none, none, some w723, none, none, none, none, none,
  none, none, none, none, none, some w1330, none, none, none, none, none, none,
  none, none, none, none, none, some w17988, some w18050, some w2248, some w14, some w2388, some w1260, some w2446,
  some w80, some w449, none, none, some w14880, some w2247, some w15, some w2495, some w1259, some w2543, some w85, some w204,
  none, none, none, some w4564, some w2667, none, some w12950, none, none, none, none, none,
  none, none, some w18245, some w18255, some w18511, some w15240, some w1239, some w1196, none, none, none, none,
  none, some w18252, some w3984, none, some w1182, some w2128, none, none, none, none, none, none,
  some w15125, some w13048, none, none, none, none, none, none, none, none, none, some w18755,
  some w13150, none, none, none, none, none, none, none, none, none, some w18998, some w13201,
  none, none, none, none, none, none, none, none, none, some w19152, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w14495,
  none, none, some w24152, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w23993
]
private def group28_pathWords61 : PathTable 10 := ⟨#[
  0, 165232137265, 224858240545, 298089816865, 361760323105, 444690940705, 517983196705, 591183181345, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 444690940690, 0, 0,
  0, 728121033490, 0, 0, 0, 299196965395, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 389104935220, 421233465940,
  517985411380, 0, 654816918100, 728117618260, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517985284390, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591183155815, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662837470840, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 709794883465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10295543601, 14908282401, 18699809569, 23211909921, 27289744161, 32374080289, 36949095201,
  40926266145, 45507564593, 0, 0, 14053640034, 18699809554, 23211909906, 27289744146, 32374080274,
  36949095186, 40926266130, 45507564594, 0, 0, 0, 18699810339, 24319058451, 0,
  32374088211, 0, 0, 0, 0, 0, 0, 0, 24319058484,
  26364910164, 32374088244, 36949074228, 40922850900, 45507551540, 0, 0, 0, 0,
  0, 26327091621, 32373936741, 0, 40926057285, 45507552069, 0, 0, 0,
  0, 0, 0, 32374080294, 36948947238, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36949074231, 41427341927, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41429373816, 44362180216,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44394690441, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1168340513, 0, 0, 2023380513,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1981889108
]⟩

private def group28_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001070733863, group28_pathWords61, 3, [0, 3, 6]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group28_pathWords61.checked 19001070733863 = true from checked_of_cells (cells := group28_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w120, none, some w721, some w110, some w13, none, none,
  none, some w2, none, some w119, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w15556,
  none, some w15655, some w428, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w13392, none, some w758,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w14867, some w14879, some w209, some w14, some w11328, some w1260, some w526,
  some w80, some w449, none, none, some w183, some w51, some w15, some w4779, some w1259, some w1199, some w85, some w204,
  none, none, none, some w2286, some w111, some w2886, none, some w2760, some w1167, none, none, none,
  none, none, some w18243, some w168, none, some w1584, some w19000, none, none, none, none, none,
  none, some w308, some w169, some w284, none, some w1100, none, none, none, none, none, none,
  some w336, some w174, some w1175, some w1875, none, none, none, none, none, none, none, some w15238,
  some w167, none, none, none, none, none, none, none, none, none, some w15350, some w161,
  none, none, none, none, none, none, none, none, none, some w15417, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w17244,
  none, none, none, some w250, some w10041, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w9132, some w24902, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24891
]
private def group28_pathWords62 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690940705, 0, 591149754145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 444690940690, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 436635902260,
  0, 591185518900, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591183155830, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10613314609, 14053639969, 18630613537, 23211909921, 27289743921, 32374080289, 36344969761,
  40926266145, 45507564593, 0, 0, 14049315234, 18630613554, 23211909906, 27793183794, 32374080274,
  36946859634, 40926266130, 45507564594, 0, 0, 0, 18699809299, 23211909651, 27289743891,
  0, 36949094931, 40926290451, 0, 0, 0, 0, 0, 24319041844,
  27793170740, 0, 36345356596, 41429705012, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36946650981, 0, 45507285829, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40921805910, 45507294294, 0, 0,
  0, 0, 0, 0, 0, 36948947239, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41427341944, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44362180489, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1134913313, 0, 0, 0,
  2271560481, 2557893153, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271584820, 2589356596, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2589209208
]⟩

private def group28_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19138509619751, group28_pathWords62, 3, [0, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group28_pathWords62.checked 19138509619751 = true from checked_of_cells (cells := group28_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group28_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w120, none, some w809, some w110, some w13, none, none,
  none, some w2, none, some w119, none, some w808, none, some w12, none, none, none, some w25,
  none, some w322, none, none, none, none, none, none, none, none, some w77, none,
  none, some w426, some w428, none, none, none, none, none, none, some w66, none, some w967,
  none, none, none, none, none, none, none, none, some w74, some w3435, some w6212, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2248, some w12845, some w2388, some w1260, some w18754,
  some w80, some w449, none, none, some w183, some w2247, some w12844, some w2495, some w1259, some w18753, some w85, some w204,
  none, none, none, some w158, some w1120, some w1789, none, none, some w11483, none, none, none,
  none, none, some w264, some w168, none, some w1584, some w2603, none, none, none, none, none,
  none, some w308, some w169, some w5833, some w2299, none, none, none, none, none, none, none,
  some w336, some w174, some w8579, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w9112, none, some w250, some w24893, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3957, some w1670, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4318
]
private def group28_pathWords63 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690940705, 0, 591185527585, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 444690940690, 0, 591185527570,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591129704020, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 591129692005, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129703510, 654784408150, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18699809569, 24319050529, 27289744161, 32374080289, 36948964129,
  40926266145, 45507564593, 0, 0, 14049315234, 18699809554, 24319050514, 27289744146, 32374080274,
  36948964114, 40926266130, 45507564594, 0, 0, 0, 18630613539, 22675038739, 27186993699,
  0, 0, 40924193299, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36345356596, 40926290484, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945606469, 41373878117, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373889622, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1732616993, 0,
  2271560481, 2589225761, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309108822, 2585867350, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585867384
]⟩

private def group28_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19138509947431, group28_pathWords63, 3, [0, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group28_pathWords63.checked 19138509947431 = true from checked_of_cells (cells := group28_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch76 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group28_seed0, group28_seed1, group28_seed2, group28_seed3, group28_seed4, group28_seed5, group28_seed6, group28_seed7, group28_seed8, group28_seed9, group28_seed10, group28_seed11, group28_seed12, group28_seed13, group28_seed14, group28_seed15, group28_seed16, group28_seed17, group28_seed18, group28_seed19, group28_seed20, group28_seed21, group28_seed22, group28_seed23, group28_seed24, group28_seed25, group28_seed26, group28_seed27, group28_seed28, group28_seed29, group28_seed30, group28_seed31, group28_seed32, group28_seed33, group28_seed34, group28_seed35, group28_seed36, group28_seed37, group28_seed38, group28_seed39, group28_seed40, group28_seed41, group28_seed42, group28_seed43, group28_seed44, group28_seed45, group28_seed46, group28_seed47, group28_seed48, group28_seed49, group28_seed50, group28_seed51, group28_seed52, group28_seed53, group28_seed54, group28_seed55, group28_seed56, group28_seed57, group28_seed58, group28_seed59, group28_seed60, group28_seed61, group28_seed62, group28_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end
