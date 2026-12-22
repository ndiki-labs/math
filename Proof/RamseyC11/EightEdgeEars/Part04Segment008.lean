module
import all RamseyC11.EightEdgeEars.Part01
import all RamseyC11.CliqueEarChecking
import all RamseyC11.FiveClique.Part02
import all RamseyC11.TriangleFree.Part01

import all RamseyC11.EightEdgeEars.Part04Segment007


section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group15_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, none, some w853, none, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w633, none, some w215, none, none, none, none, none, none, some w66, some w1557, none,
  none, none, none, none, none, none, none, none, some w74, none, some w812, none,
  none, none, none, none, none, none, none, some w81, some w7490, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1844, some w2116, some w342, some w14, some w3830, some w275, some w526,
  some w80, some w1334, none, none, some w183, some w349, some w15, none, some w289, none, some w85, some w1358,
  none, none, none, some w1431, some w111, none, some w1158, none, none, none, none, none,
  none, none, some w1968, some w1571, some w2389, none, some w1587, some w1130, none, none, none, none,
  none, some w2332, some w169, none, some w1160, none, none, none, none, none, none, none,
  some w336, some w174, some w3287, some w1793, none, none, none, none, none, none, none, some w385,
  some w167, some w8591, none, none, none, none, none, none, none, none, some w1904, some w161,
  none, none, none, none, none, none, none, none, none, some w1998, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, some w1499, none, some w2430, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w1788, none, some w3133, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2434
]
private def group15_pathWords0 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 0, 508219136545, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  508292636980, 0, 661982312020, 0, 0, 0, 0, 0, 0,
  444690731845, 509115241285, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982042215, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434087473, 14049384993, 18631729953, 23211909921, 27788589601, 31768290081, 36344969761,
  40926266145, 45506446113, 0, 0, 14049315234, 18631729938, 23211909906, 0, 31768290066,
  0, 40926266130, 45506446098, 0, 0, 0, 18631729683, 23211909651, 0,
  31768289811, 0, 0, 0, 0, 0, 0, 0, 23229767988,
  27256299828, 31819702580, 0, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 28078904133, 32373871429, 0, 41373894501, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41376045174, 43506751606, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43506751591, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877608, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751113, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 2019902241,
  0, 2556773153, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023366964, 0, 2587391572, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586002791
]⟩

private def group15_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039106978343, group15_pathWords0, 3, [0, 3, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 40
  validPaths := (show group15_pathWords0.checked 18039106978343 = true from checked_of_cells (cells := group15_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, none, some w132, none, some w110, some w13, none, none,
  none, some w2, none, none, some w131, none, none, some w12, none, none, none, some w25,
  none, none, some w921, none, none, none, none, none, none, none, some w77, none,
  some w633, none, none, none, none, none, none, none, none, some w66, some w1557, none,
  some w1910, none, none, none, none, none, none, none, some w74, none, some w812, none,
  none, none, none, none, none, none, none, some w81, some w11743, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1844, some w2116, some w342, some w14, some w245, some w275, some w526,
  some w80, some w1334, none, none, some w183, some w349, some w15, some w258, some w289, none, some w85, some w1358,
  none, none, none, some w1431, some w111, some w1373, some w1158, none, none, none, none, none,
  none, none, some w1968, some w1571, some w2389, none, none, none, none, none, none, none,
  none, some w2332, some w169, none, some w4004, some w2451, none, none, none, none, none, none,
  some w336, some w174, some w11497, some w1793, none, none, none, none, none, none, none, some w385,
  some w167, some w13161, none, none, none, none, none, none, none, none, some w1904, some w161,
  none, none, none, none, none, none, none, none, none, some w1998, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1499, none, some w2430, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2434
]
private def group15_pathWords1 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 0, 508224447265, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 508224446995,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  508292636980, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 509115241285, 0, 661982054245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982053735, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434087473, 14049384993, 18631729953, 23211909921, 27188110113, 31768290081, 36344969761,
  40926266145, 45506446113, 0, 0, 14049315234, 18631729938, 23211909906, 27188110098, 31768290066,
  0, 40926266130, 45506446098, 0, 0, 0, 18631729683, 23211909651, 27188109843,
  31768289811, 0, 0, 0, 0, 0, 0, 0, 23229767988,
  27256299828, 31819702580, 0, 0, 0, 0, 0, 0, 0,
  0, 28078904133, 32373871429, 0, 41376057189, 43506763621, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373878358, 43506751606, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43506763111, 0,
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

private def group15_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039115366951, group15_pathWords1, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group15_pathWords1.checked 18039115366951 = true from checked_of_cells (cells := group15_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w704, some w2906, none, some w1733, none, some w13, none, none,
  none, some w19360, none, none, none, some w3308, none, some w12, none, none, none, some w25,
  none, some w2005, none, none, none, some w1495, none, none, none, none, some w77, some w8678,
  some w8037, some w11707, none, some w1781, none, none, none, none, none, some w66, none, none,
  none, some w8742, none, none, none, none, none, none, some w8036, none, none, some w9494,
  none, none, none, none, none, none, none, some w8054, none, none, none, none,
  none, none, none, none, none, none, some w8071, some w1406, none, none, none, none,
  none, none, none, none, none, some w8081, none, none, none, none, none, none,
  none, none, none, none, none, some w2591, some w4764, some w3821, some w1282, none, some w6126, none,
  some w80, some w449, none, none, some w1898, some w683, some w11293, some w18347, some w5539, none, some w85, some w1132,
  none, none, none, some w678, some w111, none, some w5820, some w9289, none, some w1251, none, none,
  none, none, some w2593, some w168, some w18425, some w18710, some w3545, some w3550, none, none, none, none,
  none, some w10157, some w169, some w18612, none, some w2766, none, none, none, none, none, none,
  some w9272, some w18707, none, none, none, none, none, none, none, none, none, some w11441,
  some w18927, some w2349, none, none, none, none, none, none, none, none, some w11504, some w19042,
  none, none, none, none, none, none, none, none, none, some w11553, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w17256,
  some w1786, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w12496, none, none, none, none, some w11208,
  none, none, none, none, none, none, none, none, none, some w14857
]
private def group15_pathWords2 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 361691126305, 444690740305, 0, 581519485585, 0,
  728121033505, 0, 0, 0, 296678295970, 0, 0, 0, 581519481250,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 444690732355, 0,
  0, 0, 696213005635, 0, 0, 0, 0, 371390554420, 444690739540,
  517981951540, 581516763700, 0, 728121020980, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 696213005125, 0, 0, 0, 0,
  0, 0, 517981951030, 0, 0, 696662464630, 0, 0, 0,
  0, 0, 0, 0, 591129822055, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661984130680, 726154892920, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696141440905,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9468016785, 13599536721, 18093742625, 23211909681, 0, 32373879889, 0,
  40926266145, 45507564593, 0, 0, 14049315090, 18630611250, 22605695250, 27792593970, 31763667362,
  0, 40926266130, 45507563826, 0, 0, 0, 18630611235, 23211909651, 0,
  32373871939, 36344797731, 0, 45507563811, 0, 0, 0, 0, 23211872820,
  27793170740, 31760949812, 36945614388, 40926253620, 45507563828, 0, 0, 0, 0,
  0, 27793171221, 32373871429, 36342769941, 0, 45507555861, 0, 0, 0,
  0, 0, 0, 32373879126, 36945613878, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945728871, 41374008167, 45384680807, 0,
  0, 0, 0, 0, 0, 0, 0, 41375848056, 43508840056,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43538278281, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164126865, 1450744353, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742068, 0, 0, 0, 0, 2836543060, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222229
]⟩

private def group15_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17764388459111, group15_pathWords2, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 47
  validPaths := (show group15_pathWords2.checked 17764388459111 = true from checked_of_cells (cells := group15_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w823, none, some w431, some w1733, some w110, some w13, none, none,
  none, some w2, none, none, none, some w1559, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w1495, none, none, none, none, some w77, some w490,
  some w72, some w31383, none, some w10459, none, none, none, none, none, some w66, none, some w11705,
  none, some w154, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w13461, none, none,
  none, none, none, none, none, none, some w94, some w1406, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1501, none, none, some w2751, some w1286,
  none, some w141, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w27333, some w11408, none, some w1196, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1053,
  none, some w2349, none, none, none, none, none, none, none, none, none, some w6180,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w17240,
  none, none, some w3130, some w250, none, some w1815, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w1788, some w24342, none, some w2875,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230, none, some w14803, none, none, none, none, none, none,
  none, none, none, some w7292
]
private def group15_pathWords3 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361760323105, 0, 517983196705, 581519485585, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 581519517970,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 696213005635, 0, 0, 0, 0, 371390554420, 444690731860,
  517982987860, 581475832660, 0, 696213005620, 0, 0, 0, 0, 0,
  444690731845, 0, 581475832645, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 701243726215, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 726154892920, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18162939425, 0, 0, 32373954081, 36946859553,
  0, 45507564321, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 32364455220, 36342239540, 0, 45507551540, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 0, 45384680807, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45384685176,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1126594705, 0, 0, 1985231393,
  2271560481, 0, 2844222001, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023366964, 2299684148, 0, 2844222004, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671, 0, 2836542823,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2836604536
]⟩

private def group15_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039266364199, group15_pathWords3, 2, [0, 3, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group15_pathWords3.checked 18039266364199 = true from checked_of_cells (cells := group15_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, some w730, some w845, none, some w1044, some w228, some w50, none, none, none, some w25,
  some w1589, some w1527, none, some w1327, some w227, some w56, none, none, none, none, some w27, some w344,
  some w401, some w311, none, some w461, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, none,
  none, none, none, none, some w436, some w683, some w15, some w5530, some w2444, some w10213, some w124, some w88,
  none, none, none, some w678, some w111, some w11314, some w2443, some w9289, some w123, some w93, none, none,
  none, none, some w563, some w82, some w895, some w1109, some w928, some w1588, none, none, none, none,
  none, some w400, some w86, some w958, none, some w1203, none, none, none, none, none, none,
  some w479, some w90, none, none, none, none, none, none, none, none, none, some w662,
  some w113, none, none, none, none, none, none, none, none, none, some w711, some w114,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2202, none, none, none,
  none, some w894, some w398, none, none, none, none, none, none, none, none, some w1295,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4755
]
private def group15_pathWords4 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 434890119730, 0, 581519383090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361154255395, 434890119715, 0,
  581519383075, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  517983049300, 591147398740, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 15729124626, 18630611250, 23211909906, 27136662066, 31763569202,
  36344797746, 40926265650, 45507564562, 0, 0, 0, 18630611235, 23211909651, 27136662051,
  31763569187, 36344797731, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373940564, 36946712148, 41391584852, 43513312852, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36946712421, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070226, 0, 0, 0,
  0, 2271559986, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 2271559971, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586973816
]⟩

private def group15_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039266395727, group15_pathWords4, 3, [1, 2, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 34
  validPaths := (show group15_pathWords4.checked 18039266395727 = true from checked_of_cells (cells := group15_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, some w2691, none, none, none, none, none,
  some w26, some w2, some w13285, some w845, some w422, some w1044, some w228, some w50, none, none, none, some w25,
  some w3077, some w1527, some w2614, some w1327, some w227, some w56, none, none, none, none, some w27, none,
  some w265, some w19627, some w7004, some w3204, none, none, none, none, none, some w31, none, some w11715,
  some w2700, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w11714, none, some w10460, none, none,
  none, none, none, none, none, none, some w11745, none, none, none, none, none,
  none, none, none, none, none, some w11753, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, some w1503, some w4162,
  none, none, none, none, none, some w683, some w15, some w6456, some w10185, some w607, some w124, some w88,
  none, none, none, some w678, some w111, some w3655, some w2443, some w3994, some w123, some w93, none, none,
  none, none, some w563, some w82, some w4788, some w13029, some w4369, some w546, none, none, none, none,
  none, some w675, some w86, some w4354, some w564, some w1274, none, none, none, none, none, none,
  some w725, some w90, none, none, none, none, none, none, none, none, none, some w9322,
  some w11506, some w10335, none, none, none, none, none, none, none, none, some w10300, some w11554,
  none, none, none, none, none, none, none, none, none, some w6520, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14519, none, none, some w1295,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4970, some w5498, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4319
]
private def group15_pathWords5 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 517982086465, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361205556130, 434890119730, 517983327250, 581519383090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361090352995, 434890119715, 517981947235,
  581519383075, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517981943380, 580250646100, 654733620820, 728115590740, 0, 0, 0, 0, 0,
  444690800965, 0, 591131996485, 654818550085, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591131989015, 0, 696696183175, 0, 0,
  0, 0, 0, 0, 0, 0, 662018802040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696696182665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 32373957953, 36945749313,
  0, 0, 0, 0, 0, 18630611250, 23211909906, 27180632482, 32364582450,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 18630611235, 23211909651, 27180632483,
  31763569187, 36945610083, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32364443220, 36945749780, 40926159380, 45507555860, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36343259461, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946990103, 41376175127, 43861154183, 0,
  0, 0, 0, 0, 0, 0, 0, 41396027768, 43543511416,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861153673, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1450742051,
  0, 0, 2271559971, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2271420741, 2557882693, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585867896
]⟩

private def group15_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039266398735, group15_pathWords5, 3, [2, 4, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group15_pathWords5.checked 18039266398735 = true from checked_of_cells (cells := group15_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, some w137, none, none, none, none, none, none, none,
  some w26, some w2, some w136, some w845, none, some w1044, some w228, some w50, none, none, none, some w25,
  some w744, some w1527, none, some w1327, some w227, some w56, none, none, none, none, some w27, none,
  some w401, some w311, none, some w461, none, none, none, none, none, some w31, some w5334, some w3310,
  none, some w5632, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w340, some w14, none, none, none,
  none, none, none, none, some w1478, some w359, some w15, some w11311, some w2444, some w10211, some w124, some w88,
  none, none, none, some w1463, some w111, some w14993, some w2443, some w12988, some w123, some w93, none, none,
  none, none, some w563, some w82, some w2890, some w1109, some w928, some w1588, none, none, none, none,
  none, some w675, some w86, some w8550, some w6501, some w8595, none, none, none, none, none, none,
  some w1420, some w90, none, none, none, none, none, none, none, none, none, some w1645,
  some w113, none, none, none, none, none, none, none, none, none, some w1768, some w114,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2202, none, some w12485, none,
  none, none, none, none, none, none, none, none, some w11062
]
private def group15_pathWords6 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 362514326305, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 434890119730, 0, 581519383090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 362514326035, 434890119715, 0,
  581519383075, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 591147398740, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 517983049285, 591147398725, 0, 700643309125, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18916942625, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 15729124370, 18916942610, 23211909906, 26868226610, 31763569202,
  36343749170, 40926265650, 45507564562, 0, 0, 0, 18916942355, 23211909651, 26868226595,
  31763569187, 36343749155, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373872212, 36946712148, 41391584852, 43513312852, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36946712133, 41391584837, 43513312837, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572600, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070226, 0, 1416071442, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1416071443
]⟩

private def group15_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039266403855, group15_pathWords6, 3, [1, 2, 4]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group15_pathWords6.checked 18039266403855 = true from checked_of_cells (cells := group15_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, some w84, none, none, none, none, none, none,
  some w26, some w2, some w7442, some w83, none, some w1044, some w228, some w50, none, none, none, some w25,
  some w10383, some w322, none, some w1327, some w227, some w56, none, none, none, none, some w27, none,
  some w401, some w311, none, some w461, none, none, none, none, none, some w31, none, some w5620,
  none, none, none, none, none, none, none, none, some w34, some w3001, none, some w3885,
  none, none, none, none, none, none, none, some w5083, none, none, none, none,
  none, none, none, none, none, none, some w5357, none, none, none, none, none,
  none, none, none, none, none, some w5368, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w202, some w2251, none, none,
  none, none, none, none, none, some w683, some w203, some w4774, some w2444, some w913, some w124, some w88,
  none, none, none, some w678, some w1120, some w4335, some w2443, some w881, some w123, some w93, none, none,
  none, none, some w563, some w82, some w2890, some w1109, some w928, some w1588, none, none, none, none,
  none, some w675, some w86, some w4164, some w9354, some w5289, none, none, none, none, none, none,
  some w725, some w90, some w9355, some w6954, none, none, none, none, none, none, none, some w13027,
  some w7955, none, none, none, none, none, none, none, none, none, some w15316, some w8603,
  none, none, none, none, none, none, none, none, none, some w15369, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1385, none, some w1295,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w9136
]
private def group15_pathWords7 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 434991899425, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 369710635570, 434991899410, 0, 581519383090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 369710635555, 434991899155, 0,
  581519383075, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 591147398740, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 591147394885, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147398230, 0, 700643308630, 0, 0, 0,
  0, 0, 0, 0, 591147394375, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265287800, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700639954825,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 22675039009, 27186993697, 0, 0,
  0, 0, 0, 0, 0, 18630611250, 22675038994, 27186991410, 31763569202,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 18630611235, 22675038739, 27186991395,
  31763569187, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373872212, 36946712148, 41391584852, 43513312852, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36946712389, 41391580997, 43790206789, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 41391584342, 43513312342, 0, 0,
  0, 0, 0, 0, 0, 36945618247, 41391580487, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41374078072, 43789997176,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43509958537, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1737073171, 0, 2271559971, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309100630
]⟩

private def group15_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039266657807, group15_pathWords7, 3, [2, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group15_pathWords7.checked 18039266657807 = true from checked_of_cells (cells := group15_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w845, some w1111, some w1044, some w228, some w50, none, none, none, some w25,
  none, some w1527, some w1556, some w1327, some w227, some w56, none, none, none, none, some w27, some w344,
  none, some w311, some w598, some w461, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, none,
  none, none, none, none, some w436, some w683, some w15, some w1618, some w2444, some w10213, some w124, some w88,
  none, none, none, some w678, some w111, some w2287, some w2443, some w9289, some w123, some w93, none, none,
  none, none, some w563, some w82, some w895, some w2296, some w928, some w1009, none, none, none, none,
  none, some w400, some w86, some w958, some w1057, some w1203, none, none, none, none, none, none,
  some w479, some w90, none, none, none, none, none, none, none, none, none, some w662,
  some w113, none, none, none, none, none, none, none, none, none, some w711, some w114,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2800, none, none, none, some w1295,
  some w611, none, none, none, none, none, none, none, none, some w6858, some w7807, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w11160
]
private def group15_pathWords8 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434890119730, 508217039410, 581519383090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 434890119715, 508217039395,
  581519383075, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 591147398740, 662265427540, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 15729124626, 18630611250, 23211909906, 27180702258, 31763569202,
  36344797746, 40926265650, 45507564562, 0, 0, 0, 18630611235, 23211909651, 27180702243,
  31763569187, 36344797731, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373940564, 36945622612, 41391584852, 43790136916, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36946712421, 41391589221, 43790206821, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413203, 0,
  0, 0, 2271559971, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 2309169492, 2585884244, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585876088
]⟩

private def group15_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039268491855, group15_pathWords8, 3, [2, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 34
  validPaths := (show group15_pathWords8.checked 18039268491855 = true from checked_of_cells (cells := group15_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, some w730, some w845, some w1111, some w1044, some w228, some w50, none, none, none, some w25,
  some w1589, some w1527, some w1556, some w1327, some w227, some w56, none, none, none, none, some w27, none,
  some w401, some w311, some w598, some w461, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, none,
  none, none, none, none, none, some w683, some w15, some w1618, some w2444, some w913, some w124, some w88,
  none, none, none, some w678, some w111, some w2287, some w2443, some w881, some w123, some w93, none, none,
  none, none, some w563, some w82, some w2890, some w1109, some w928, some w1009, none, none, none, none,
  none, some w675, some w86, some w958, some w1057, some w1203, none, none, none, none, none, none,
  some w725, some w90, none, none, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2800, none, none, none, some w1295,
  some w611, none, none, none, none, none, none, none, none, some w14659, some w6072, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4755
]
private def group15_pathWords9 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 434890119730, 508217039410, 581519383090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361154255395, 434890119715, 508217039395,
  581519383075, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 591147398740, 662265427540, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 0, 18630611250, 23211909906, 27180702258, 31763569202,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 18630611235, 23211909651, 27180702243,
  31763569187, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373872212, 36946712148, 41391584852, 43790136916, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36946712421, 41391589221, 43790206821, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413203, 0,
  0, 0, 2271559971, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 2309101140, 2586973780, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586973816
]⟩

private def group15_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039268492815, group15_pathWords9, 3, [2, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 34
  validPaths := (show group15_pathWords9.checked 18039268492815 = true from checked_of_cells (cells := group15_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w137, none, none, none, none, none, none, none,
  some w26, some w2, some w136, some w845, some w1111, some w1044, none, some w50, none, none, none, none,
  none, none, none, none, none, some w56, none, none, none, none, some w27, none,
  none, some w311, some w598, some w461, none, none, none, none, none, some w31, some w833, some w3310,
  some w5910, some w5632, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2876, some w130, some w340, some w14, none, none, none,
  none, none, none, none, some w1478, some w359, some w15, some w1618, some w2444, some w10211, some w124, some w88,
  none, none, none, some w678, some w18175, some w3655, some w4781, some w7910, some w123, some w93, none, none,
  none, none, some w201, some w82, none, some w1820, some w928, some w1009, none, none, none, none,
  none, some w239, some w86, some w7927, some w6501, some w6173, none, none, none, none, none, none,
  some w1420, some w90, none, none, none, none, none, none, none, none, none, some w1645,
  some w113, none, none, none, none, none, none, none, none, none, some w1768, some w114,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w12485, none,
  some w24001, some w894, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2204, some w1686, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17571
]
private def group15_pathWords10 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 362514326305, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 434890119730, 508217039410, 581519383090,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 662265427540, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 591147398725, 662265427525, 700643309125, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004865, 15729124673, 18916942625, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 15729124370, 18916942610, 23211909906, 27180702258, 31763569202,
  36343749170, 40926265650, 45507564562, 0, 0, 0, 18630611235, 22657143075, 27180632483,
  31763564963, 36344961443, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36946671188, 41391584852, 43790136916, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946671173, 41391584837, 43790136901, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572600, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1416071442, 0,
  1984010802, 2271559986, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371077, 2309169477, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309166183
]⟩

private def group15_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901829546511, group15_pathWords10, 3, [1, 4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 34
  validPaths := (show group15_pathWords10.checked 17901829546511 = true from checked_of_cells (cells := group15_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w845, none, some w1044, some w228, some w50, none, none, none, some w25,
  none, some w1527, none, some w1327, some w227, some w56, none, none, none, none, some w27, some w782,
  none, some w311, none, some w461, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w274, some w14, some w302, none, none,
  none, none, none, none, some w1477, some w273, some w15, some w303, some w2444, some w11404, some w124, some w88,
  none, none, none, some w1052, some w111, some w1121, some w2443, some w12981, some w123, some w93, none, none,
  none, none, some w1582, some w82, none, some w2296, some w928, some w1588, none, none, none, none,
  none, some w675, some w86, some w958, none, some w1203, none, none, none, none, none, none,
  some w725, some w90, some w3166, some w6958, none, none, none, none, none, none, none, some w1552,
  some w113, none, none, none, none, none, none, none, none, none, some w1745, some w114,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2800, none, some w1385, none, some w1295,
  none, none, none, none, none, none, none, some w5211, none, some w14661, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w9136
]
private def group15_pathWords11 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434890119730, 0, 581519383090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 434890119715, 0,
  581519383075, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 591147398740, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18648507169, 23211909921, 27238441761, 0, 0,
  0, 0, 0, 0, 15729120274, 18648507154, 23211909906, 27238441746, 31763569202,
  36326971954, 40926265650, 45507564562, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  31763569187, 36326971939, 40926265635, 45507564563, 0, 0, 0, 0, 23498207764,
  27793175060, 0, 36945622612, 41391584852, 43513312852, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36946712421, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 41391572342, 43790206806, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413203, 0,
  1737073171, 0, 2271559971, 0, 0, 0, 0, 0, 0,
  0, 1737073172, 0, 2309101396, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309100630
]⟩

private def group15_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039266918927, group15_pathWords11, 3, [2, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 40
  validPaths := (show group15_pathWords11.checked 18039266918927 = true from checked_of_cells (cells := group15_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, some w3722, none, none, none,
  some w26, some w2, some w730, none, some w13339, some w1044, some w354, some w50, none, none, none, some w25,
  some w1589, none, some w4197, some w1327, some w3319, some w56, none, none, none, none, some w27, none,
  some w401, none, some w215, some w3203, none, none, none, none, none, some w31, none, none,
  some w9483, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w3437, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w11754, none, none, none, none, none, none,
  none, none, none, none, none, some w4982, some w130, some w1318, some w14, none, none, none,
  some w2344, some w5575, none, none, none, some w683, some w15, some w14999, some w11358, some w913, some w124, some w771,
  none, none, none, some w678, some w111, some w4773, some w2443, some w881, some w123, some w93, none, none,
  none, none, some w4140, some w82, some w9262, some w1109, some w9349, some w8632, none, none, none, none,
  none, some w4775, some w86, none, some w7960, some w9372, none, none, none, none, none, none,
  some w4582, some w90, some w4365, some w679, none, none, none, none, none, none, none, some w4790,
  some w657, some w1357, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w13193, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14578, none,
  some w611, some w5513, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w12603, some w6431, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17750
]
private def group15_pathWords12 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 662021039425,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 0, 508217099170, 581519383090,
  662372242450, 728121033010, 0, 0, 0, 298089816595, 361154255395, 0, 508216650115,
  581519383075, 661983160195, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 661982312020, 726155163220, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662021038405, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 653810287975, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696731980825,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11333494081, 15729124673, 18630588961, 23211909921, 0, 0, 0,
  41398265153, 43545748801, 0, 0, 0, 18630611250, 23211909906, 27180762018, 31763568690,
  36344959906, 40926265650, 43896951826, 0, 0, 0, 18630611235, 23211909651, 27180312963,
  31763569187, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211516436,
  27793175060, 32273208916, 36946712148, 41376314900, 45503092308, 0, 0, 0, 0,
  0, 27786879301, 32373940549, 0, 41398264133, 43545747781, 0, 0, 0,
  0, 0, 0, 32273208406, 36946711638, 40863142998, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 35334997351, 40854701415, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951833, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1985223043, 0, 2557891603, 2844221731, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553946471, 2843943271,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2721609241
]⟩

private def group15_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039274751503, group15_pathWords12, 3, [2, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 48
  validPaths := (show group15_pathWords12.checked 18039274751503 = true from checked_of_cells (cells := group15_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w994, some w627, some w1733, some w485, some w13, none, none,
  none, some w2, none, none, none, some w1559, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w9501, none, none, none, none, some w77, none,
  none, some w426, some w62, some w1191, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, some w32760,
  none, none, none, none, none, none, none, some w81, none, some w325, none, none,
  none, none, none, none, none, none, some w94, some w1406, none, none, none, none,
  none, none, none, none, none, some w6224, none, none, none, none, none, none,
  none, none, none, none, none, some w2591, none, some w209, some w14, some w2668, some w12908, some w526,
  some w80, some w2764, none, none, some w1898, some w11268, some w15, some w11317, some w4151, none, some w85, some w204,
  none, none, none, some w678, some w111, none, none, none, some w13066, none, none, none,
  none, none, some w2593, some w168, none, some w9298, some w1921, some w9390, none, none, none, none,
  none, some w3393, some w169, some w1218, some w282, some w29688, none, none, none, none, none, none,
  some w3400, some w174, some w28244, some w1356, none, none, none, none, none, none, none, some w2811,
  some w2213, some w2349, none, none, none, none, none, none, none, none, some w2761, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14615, some w17597, some w25460,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w10023, some w1595, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group15_pathWords13 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434923674145, 508219267105, 581519485585, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 581519517970,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 726160336195, 0, 0, 0, 0, 371390554420, 0,
  0, 591129704020, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 726160323670, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 726154892920, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701244080665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9468016785, 0, 18630613537, 23211909921, 27182929953, 31763671185, 36344969761,
  40926266145, 43827755041, 0, 0, 14049315090, 18630289682, 23211909906, 27182729490, 31763704082,
  0, 40926266130, 45507564594, 0, 0, 0, 18630611235, 23211909651, 0,
  0, 0, 38965568835, 0, 0, 0, 0, 0, 23211872820,
  27793170740, 0, 36794758740, 40837019220, 45384693332, 0, 0, 0, 0,
  0, 27792581445, 32373871429, 36945606501, 41390606181, 45385020229, 0, 0, 0,
  0, 0, 0, 32364442710, 36945605718, 38965556310, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36794746215, 40837006695, 45384680807, 0,
  0, 0, 0, 0, 0, 0, 0, 38960125560, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2182313556, 2435020372, 2836563764, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2436126328,
  2721339000, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group15_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039270687271, group15_pathWords13, 3, [3, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group15_pathWords13.checked 18039270687271 = true from checked_of_cells (cells := group15_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w2906, some w132, none, some w110, some w13, none, none,
  none, some w2, none, some w1491, some w131, none, some w32142, some w12, none, none, none, some w25,
  none, some w2005, some w921, none, some w19781, none, none, none, none, none, some w77, some w344,
  some w15574, none, some w2917, some w1781, none, none, none, none, none, some w66, none, none,
  some w1910, none, none, none, none, none, none, none, some w74, none, some w8728, none,
  none, none, none, none, none, none, none, some w81, some w31853, some w19965, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w168, some w895, none, some w3545, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w479, none, some w28492, none, none, none, none, none, none, none, none, none,
  some w18858, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1841, some w1788, none, some w5220, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w24099, none, some w17648, none, none, none, none, none,
  none, none, none, none, some w6071
]
private def group15_pathWords14 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690740305, 508224447265, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 444690810130, 508224447250, 0,
  662306252050, 728121033490, 0, 0, 0, 298089816595, 0, 444690732355, 508224446995,
  0, 661984278595, 0, 0, 0, 0, 0, 371390554420, 444690800980,
  508168415620, 0, 654820059700, 728121020980, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 661982054245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 662265219190, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 653969724775, 728067347815, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793170740, 32373940564, 0, 40926253620, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 0, 40873107798, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40872580455, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073204, 2023366964, 0, 2557890868, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2017665366, 0, 2554536278, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586973543
]⟩

private def group15_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039014703719, group15_pathWords14, 2, [3, 5, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group15_pathWords14.checked 18039014703719 = true from checked_of_cells (cells := group15_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w10367, some w11630, some w3, some w1301, some w84, some w132, none, none, none, none, none,
  some w6534, some w2, some w1300, some w83, some w131, some w31270, some w11733, some w7022, none, none, none, some w25,
  some w6538, some w322, some w921, some w31269, some w11732, some w9506, none, none, none, none, some w11649, none,
  none, some w311, none, some w461, none, none, none, none, none, some w11670, none, none,
  none, some w19871, none, none, none, none, none, none, some w11683, some w3001, some w5909, some w3885,
  none, none, none, none, none, none, none, none, none, some w3445, none, none,
  none, none, none, none, none, none, some w5358, none, none, none, none, none,
  none, none, none, none, none, some w5369, none, none, none, none, none, none,
  none, none, none, none, none, some w18022, some w12776, some w209, some w202, some w245, some w3061, none,
  none, none, none, none, none, some w683, some w203, some w258, some w7343, some w12971, some w9338, some w9406,
  none, none, none, some w678, some w1120, some w1373, some w5540, some w12970, some w11475, some w11619, none, none,
  none, none, some w14972, some w15021, none, some w2296, some w928, some w1588, none, none, none, none,
  none, some w15020, some w12894, some w4164, some w7956, some w5289, none, none, none, none, none, none,
  some w15063, some w18711, some w9355, some w6954, none, none, none, none, none, none, none, none,
  none, some w15370, none, none, none, none, none, none, none, none, some w11502, some w5861,
  none, none, none, none, none, none, none, none, none, some w9370, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1385, none, none,
  none, some w25708, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12657
]
private def group15_pathWords15 : PathTable 10 := ⟨#[
  0, 153167877745, 217592387185, 298089816865, 371322364705, 434991899425, 508224447265, 0, 0,
  0, 0, 0, 251662788370, 298089816850, 371322364690, 434991899410, 508224447250, 568385968690,
  653999412130, 728069730610, 0, 0, 0, 298089816595, 371322364435, 434991899155, 508224446995,
  568385968675, 653999411875, 728069730595, 0, 0, 0, 0, 371266333060, 0,
  0, 591147398740, 0, 700643309140, 0, 0, 0, 0, 0,
  442703190085, 0, 0, 0, 700643297125, 0, 0, 0, 0,
  0, 0, 486181274710, 591147398230, 662265365590, 700643308630, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 700643296615, 0, 0,
  0, 0, 0, 0, 0, 0, 662265357640, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700641072265,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433956977, 15728924273, 18630613537, 22675039009, 27188110113, 31764027937, 0,
  0, 0, 0, 0, 0, 18630611250, 22675038994, 27188110098, 31764025650,
  35524121506, 40874963250, 45504358162, 0, 0, 0, 18630611235, 22675038739, 27188109843,
  31764025635, 35524121251, 40874963235, 45504358163, 0, 0, 0, 0, 23204112772,
  27668949380, 0, 36945622612, 41391584852, 43513312852, 0, 0, 0, 0,
  0, 27668420677, 30386329669, 36946712389, 41391585349, 43790206789, 0, 0, 0,
  0, 0, 0, 30377870422, 36945622102, 41391584342, 43513312342, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 43513300327, 0,
  0, 0, 0, 0, 0, 0, 0, 41374147912, 43790067016,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43511075977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1737073171, 0, 0, 0, 2844029219, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2736878678
]⟩

private def group15_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039283433991, group15_pathWords15, 3, [2, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group15_pathWords15.checked 18039283433991 = true from checked_of_cells (cells := group15_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w137, none, some w132, none, none, none, none, none,
  some w26, some w2, some w136, none, some w131, some w1044, none, some w50, none, none, none, none,
  none, none, none, none, none, some w56, none, none, none, none, some w27, none,
  none, none, none, some w461, none, none, none, none, none, some w31, some w833, none,
  some w650, some w5632, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w3445, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2876, some w130, some w340, some w2440, some w245, some w2670, none,
  none, none, none, none, some w1478, some w359, some w2536, some w258, some w2669, some w10211, some w124, some w88,
  none, none, none, some w678, some w18175, none, some w5540, some w7910, some w123, some w93, none, none,
  none, none, some w201, some w82, none, none, none, some w1746, none, none, none, none,
  none, some w239, some w86, some w2339, some w4814, some w19086, none, none, none, none, none, none,
  some w1420, some w90, some w1873, some w5581, none, none, none, none, none, none, none, some w1645,
  some w113, some w29224, none, none, none, none, none, none, none, none, some w1768, some w114,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2065, none,
  some w14581, none, none, some w2964, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2204, none, none, some w17783, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w25084
]
private def group15_pathWords16 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 362514326305, 0, 508224447265, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 0, 508224447250, 581519383090,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 0, 662265169765, 700643309125, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700643296615, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004865, 15729124673, 18916942625, 23161578273, 27188110113, 31751512865, 0,
  0, 0, 0, 0, 15729124370, 18916942610, 23161578258, 27188110098, 31751512850,
  36343749170, 40926265650, 45507564562, 0, 0, 0, 18630611235, 22657143075, 0,
  31764025635, 36344961443, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 0, 43781748308, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946711653, 41390737253, 43781748293, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711638, 41391573110, 43790206038, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 41391572327, 43790206055, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572600, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1418306322, 0,
  1985251602, 0, 0, 2844222482, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371077, 0, 0, 2736887877, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2736358503
]⟩

private def group15_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901844193807, group15_pathWords16, 3, [1, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 40
  validPaths := (show group15_pathWords16.checked 17901844193807 = true from checked_of_cells (cells := group15_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells17 : List (Option (WordWitness 10)) := [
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
  none, none, none, none, none, none, none, none, none, none, some w11048, some w4305,
  none, some w149, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7252, none, some w1385, none, none,
  none, none, none, none, none, none, none, some w5211
]
private def group15_pathWords17 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 983070017, 1165531681, 0, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1165531683, 0,
  1737073171, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073172
]⟩

private def group15_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039015227919, group15_pathWords17, 3, [0, 2, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group15_pathWords17.checked 18039015227919 = true from checked_of_cells (cells := group15_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, some w132, none, none, none, none, none,
  some w26, some w2, some w9418, none, some w131, some w1044, some w228, some w50, none, none, none, some w25,
  some w13301, none, some w921, some w1327, some w227, some w56, none, none, none, none, some w27, none,
  none, none, none, some w461, none, none, none, none, none, some w31, some w944, none,
  some w650, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, some w3445, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w342, some w14, some w245, some w3061, none,
  none, none, none, none, some w1570, some w349, some w15, some w258, some w7343, some w11401, some w124, some w88,
  none, none, none, some w1431, some w111, some w1373, some w5540, some w12975, some w123, some w93, none, none,
  none, none, some w1687, some w82, some w1672, none, none, some w1588, none, none, none, none,
  none, some w1816, some w86, none, some w6153, some w1542, none, none, none, none, none, none,
  some w725, some w90, some w1873, some w5581, none, none, none, none, none, none, none, some w781,
  some w113, some w15370, none, none, none, none, none, none, none, none, some w1576, some w114,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6052, none,
  none, some w7300, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w936
]
private def group15_pathWords18 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 508224447265, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 371384752690, 0, 508224447250, 581519383090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 371384752675, 0, 508224446995,
  581519383075, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 662265169765, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 700643296615, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18631729953, 23211909921, 27188110113, 31764027937, 0,
  0, 0, 0, 0, 15729054738, 18631729938, 23211909906, 27188110098, 31764025650,
  36058536498, 40926265650, 45507564562, 0, 0, 0, 18631729683, 23211909651, 27188109843,
  31764025635, 36058536483, 40926265635, 45507564563, 0, 0, 0, 0, 23229772308,
  27793175060, 31819706900, 0, 0, 43513312852, 0, 0, 0, 0,
  0, 28078973253, 32373940549, 0, 41373960037, 43789879141, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 41391573110, 43790206038, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43513300327, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1988731411, 0, 0, 2844152851, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2736866663
]⟩

private def group15_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039350247951, group15_pathWords18, 3, [2, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group15_pathWords18.checked 18039350247951 = true from checked_of_cells (cells := group15_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w4394, some w797, some w4199, some w721, some w110, some w13, none, none,
  none, some w2, some w4396, none, some w3562, none, none, some w12, none, none, none, some w25,
  none, none, some w3872, none, none, some w32983, none, none, none, none, some w77, none,
  some w401, some w97, some w31904, some w2570, none, none, none, none, none, some w66, none, some w31628,
  some w4652, some w3332, none, none, none, none, none, none, some w74, none, none, some w758,
  none, none, none, none, none, none, none, some w15651, none, none, none, none,
  none, none, none, none, none, none, some w15691, none, none, none, none, none,
  none, none, none, none, none, some w15723, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w14, none, none, none,
  none, some w449, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w264, none, none, none, none, some w5599, none, none, none, none,
  none, none, none, none, none, some w1100, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2524,
  some w1786, none, none, none, none, some w2165, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724, none, none, none, none, some w3817,
  none, none, none, none, none, none, none, none, none, some w25025
]
private def group15_pathWords19 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361627223905, 434926880545, 517982078305, 591149754145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 361760323090, 0, 517983196690, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 517981955395,
  0, 0, 728116585795, 0, 0, 0, 0, 371390554420, 0,
  517983049300, 591146415700, 654758319700, 728116696660, 0, 0, 0, 0, 0,
  444690731845, 0, 591136166725, 654815961925, 728120763205, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591149752615, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662303019640, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701243664265,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211909921, 0, 0, 0,
  0, 45507564593, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  0, 0, 0, 0, 45507547700, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 45507285829, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1135183649, 1450744353, 0, 0,
  0, 0, 2739234593, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372, 0, 0, 0, 0, 2844205364, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2725647173
]⟩

private def group15_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997992999, group15_pathWords19, 2, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group15_pathWords19.checked 18038997992999 = true from checked_of_cells (cells := group15_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells20 : List (Option (WordWitness 10)) := [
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
  none, none, none, none, none, none, none, none, none, none, none, some w2140,
  none, none, none, some w751, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6063, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group15_pathWords20 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 0, 1164392993, 0, 0, 0,
  2271560241, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2309191252, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group15_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040071799319, group15_pathWords20, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group15_pathWords20.checked 18040071799319 = true from checked_of_cells (cells := group15_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w704, some w994, none, some w807, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  some w265, some w426, none, some w419, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w116, some w14, some w5248, some w1901, some w526,
  some w80, some w141, none, none, some w183, some w121, some w15, some w1725, none, some w1573, some w85, some w142,
  none, none, none, some w158, some w111, none, none, none, none, none, none, none,
  none, none, some w264, some w168, some w1322, some w1143, some w1226, some w1036, none, none, none, none,
  none, some w752, some w169, some w1218, none, some w1110, none, none, none, none, none, none,
  some w862, some w174, none, none, none, none, none, none, none, none, none, some w1053,
  some w167, none, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, some w5479, none, some w2140,
  none, none, none, none, none, some w244, none, none, none, some w2959, none, none,
  none, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3139
]
private def group15_pathWords21 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361691126305, 434923674145, 0, 581519514145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  517981943380, 591129704020, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630611745, 23211909921, 27170216481, 31763700257, 36344969761,
  40926266145, 45507564321, 0, 0, 14049315234, 18630611730, 23211909906, 27182729634, 0,
  36344969634, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373871444, 36945606228, 41373890132, 43546867284, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 36945606501, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714634801, 0, 1164392993, 0, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 1164413234, 0, 0,
  0, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844222772
]⟩

private def group15_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040071803687, group15_pathWords21, 3, [0, 1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group15_pathWords21.checked 18040071803687 = true from checked_of_cells (cells := group15_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w24, some w3177, some w3, some w5317, some w84, none, some w6565, some w110, some w13, none, none,
  none, some w2, none, some w83, none, none, none, some w12, none, none, none, some w25,
  none, some w322, none, none, none, none, none, none, none, none, some w77, none,
  some w265, some w97, none, some w790, none, none, none, none, none, some w66, none, some w1059,
  none, none, none, none, none, none, none, none, some w74, some w905, none, some w758,
  none, none, none, none, none, none, none, some w798, none, none, none, none,
  none, none, none, none, none, none, some w1511, none, none, none, none, none,
  none, none, none, none, none, some w1779, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w202, some w1216, some w1901, some w27934,
  some w80, some w29777, none, none, some w8470, some w121, some w203, some w1232, none, some w9323, some w85, some w204,
  none, none, none, some w158, some w1120, some w1789, none, some w2150, none, none, none, none,
  none, none, some w264, some w168, some w1374, some w1143, some w1403, some w9410, none, none, none, none,
  none, some w308, some w169, some w9310, some w7948, some w1100, none, none, none, none, none, none,
  some w336, some w174, some w1175, some w1875, none, none, none, none, none, none, none, some w7924,
  some w7400, none, none, none, none, none, none, none, none, none, some w9348, some w7962,
  none, none, none, none, none, none, none, none, none, some w9371, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3951, some w149, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w23866, none, some w2111, none, none, none, none,
  none, none, none, none, none, some w17570
]
private def group15_pathWords22 : PathTable 10 := ⟨#[
  0, 182946518065, 233345423905, 298089816865, 370247506465, 434991899425, 0, 591151843105, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 591146415700, 0, 728116573780, 0, 0, 0, 0, 0,
  444690731845, 0, 591129700165, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591146415190, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591129699655, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982172280, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696110106505,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 22675039009, 27186991905, 31763700257, 36832626465,
  40926266145, 45422561057, 0, 0, 14584088994, 18630611730, 22675038994, 27186991890, 0,
  36946990194, 40926266130, 45507564594, 0, 0, 0, 18630613539, 22675038739, 27186993699,
  0, 36946011459, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373880404, 36945606228, 40921806420, 45507294804, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36946010949, 41373886277, 45507285829, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40921805910, 45507294294, 0, 0,
  0, 0, 0, 0, 0, 36945749319, 41373885767, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376175224, 43506881656,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43543512969, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1417188129, 1737073441, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1730843461, 0, 2309100357, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309125174
]⟩

private def group15_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040072000039, group15_pathWords22, 3, [0, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group15_pathWords22.checked 18040072000039 = true from checked_of_cells (cells := group15_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w24, some w3177, some w3, some w5317, some w84, none, some w807, some w110, some w13, none, none,
  none, some w2, none, some w83, none, none, none, some w12, none, none, none, some w25,
  none, some w322, none, none, none, none, none, none, none, none, some w77, none,
  some w265, some w426, none, some w419, none, none, none, none, none, some w66, none, some w1059,
  none, none, none, none, none, none, none, none, some w74, some w3435, none, some w4039,
  none, none, none, none, none, none, none, some w798, none, none, none, none,
  none, none, none, none, none, none, some w1511, none, none, none, none, none,
  none, none, none, none, none, some w1779, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w202, some w1216, some w1901, some w526,
  some w80, some w449, none, none, some w8470, some w121, some w203, some w1232, none, some w1573, some w85, some w204,
  none, none, none, some w158, some w1120, some w1789, none, none, none, none, none, none,
  none, none, some w264, some w168, some w1374, some w1143, some w1226, some w1036, none, none, none, none,
  none, some w308, some w169, some w5833, some w7948, some w6163, none, none, none, none, none, none,
  some w336, some w174, some w8579, some w6165, none, none, none, none, none, none, none, some w7924,
  some w7400, none, none, none, none, none, none, none, none, none, some w9348, some w7962,
  none, none, none, none, none, none, none, none, none, some w9371, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3951, some w149, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1614, none, some w2111, none, none, none, none,
  none, none, none, none, none, some w3957
]
private def group15_pathWords23 : PathTable 10 := ⟨#[
  0, 182946518065, 233345423905, 298089816865, 370247506465, 434991899425, 0, 581519514145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 591129704020, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 591129700165, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129703510, 0, 696113460310, 0, 0, 0,
  0, 0, 0, 0, 591129699655, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982172280, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696110106505,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 22675039009, 27186991905, 31763700257, 36344969761,
  40926266145, 45507564593, 0, 0, 14584088994, 18630611730, 22675038994, 27186991890, 0,
  36344969634, 40926266130, 45507564594, 0, 0, 0, 18630613539, 22675038739, 27186993699,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373880404, 36945606228, 41373890132, 43546867284, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945606469, 41373886277, 43507091269, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373889622, 43546866774, 0, 0,
  0, 0, 0, 0, 0, 36945749319, 41373885767, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376175224, 43506881656,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43543512969, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1417188129, 1737073441, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073477, 0, 2309100357, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309108822
]⟩

private def group15_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040072065575, group15_pathWords23, 3, [0, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group15_pathWords23.checked 18040072065575 = true from checked_of_cells (cells := group15_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w994, none, some w807, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w1162,
  none, some w426, none, some w419, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1245, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w1899, some w116, some w14, some w302, some w1901, some w526,
  some w80, some w973, none, none, some w183, some w121, some w15, some w303, none, some w1573, some w85, some w993,
  none, none, none, some w1052, some w111, some w1121, none, none, none, none, none, none,
  none, none, some w1599, some w168, none, some w1522, some w1226, some w1036, none, none, none, none,
  none, some w308, some w169, some w1218, none, some w1110, none, none, none, none, none, none,
  some w336, some w174, some w2762, some w5854, none, none, none, none, none, none, none, some w1521,
  some w167, none, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1822, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4116,
  none, some w2425, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1841, none, some w6063, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3957
]
private def group15_pathWords24 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434923674145, 0, 581519514145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 591129704020, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 14050433569, 18630611745, 23211909921, 27238441761, 31763700257, 36344969761,
  40926266145, 45507494689, 0, 0, 14049315234, 18630611730, 23211909906, 27238441746, 0,
  36344969634, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  0, 0, 0, 0, 0, 0, 0, 0, 23498203444,
  27793170740, 0, 36945753684, 41373890132, 43546867284, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945606501, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373877622, 43507091286, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1165529889, 0, 1702400801, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073204, 0, 2309191252, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309108822
]⟩

private def group15_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040072323623, group15_pathWords24, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group15_pathWords24.checked 18040072323623 = true from checked_of_cells (cells := group15_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w823, none, some w431, none, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  some w72, none, some w62, some w4041, none, none, none, none, none, some w66, none, none,
  none, some w154, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w325, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w1501, some w14, some w2668, some w2751, some w1286,
  some w80, some w141, none, none, some w183, some w51, some w15, none, some w1387, none, some w85, some w142,
  none, none, none, some w158, some w111, none, some w2290, none, some w3068, none, none, none,
  none, none, some w264, some w168, some w7893, some w266, some w10288, some w1196, none, none, none, none,
  none, some w752, some w169, none, some w1182, some w919, none, none, none, none, none, none,
  some w862, some w174, none, some w1356, none, none, none, none, none, none, none, some w1053,
  some w2213, some w1389, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7763,
  none, none, none, none, some w772, some w3963, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w3380, some w2875,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w5503
]
private def group15_pathWords25 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361760323105, 0, 517983196705, 0, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  517982987860, 0, 662249698900, 728120824660, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18162939425, 23211909921, 27182929953, 32373954081, 36946859553,
  40926266145, 45507564321, 0, 0, 14049315234, 18630613554, 23211909906, 0, 32373949794,
  0, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 0,
  32373892419, 0, 41381487939, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373892404, 36946650708, 41381487924, 45507551540, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 0, 40926057285, 45507551541, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 0, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 40837006695, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1129740321, 0, 0, 0,
  0, 2557891361, 2740353057, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557878580, 2844222004, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739233417
]⟩

private def group15_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039002123047, group15_pathWords25, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group15_pathWords25.checked 18039002123047 = true from checked_of_cells (cells := group15_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w4394, none, some w627, none, some w485, some w13, none, none,
  none, some w2, some w4396, none, some w3562, none, none, some w12, none, none, none, some w25,
  none, none, some w3872, none, none, none, none, none, none, none, some w77, none,
  some w401, none, some w62, none, none, none, none, none, none, some w66, some w19531, none,
  some w32043, some w3332, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w19807, some w325, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w14, none, some w27300, none,
  some w80, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w264, none, some w27143, none, some w28692, none, none, none, none, none,
  none, none, some w169, none, some w4806, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2213, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  some w9977, none, some w3130, none, some w2163, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w12495, none, some w1788, none, some w14694, none,
  none, none, none, none, none, none, some w4542, none, some w8429, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w24653
]
private def group15_pathWords26 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361627223905, 0, 508219267105, 0, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 361760323090, 0, 517983196690, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 517981955395,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517983049300, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690731845, 507117151045, 0, 662103790405, 728120763205, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 662303019655, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211909921, 0, 32256509281, 0,
  40926266145, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  0, 31694821940, 0, 41381486900, 0, 0, 0, 0, 0,
  0, 0, 32373871429, 0, 40925995845, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40837006695, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 1413126177, 0, 1985231393,
  0, 2557891633, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450713396, 0, 2023366964, 0, 2557874740, 0, 0, 0, 0,
  0, 0, 0, 2023367493, 0, 2557875013, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552901991
]⟩

private def group15_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039002121767, group15_pathWords26, 2, [0, 3, 4, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group15_pathWords26.checked 18039002121767 = true from checked_of_cells (cells := group15_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w704, none, some w627, some w807, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  some w265, none, some w62, some w659, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w325, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w116, some w14, some w2668, some w5816, some w526,
  some w80, some w141, none, none, some w183, some w121, some w15, none, some w1619, some w1573, some w85, some w142,
  none, none, none, some w158, some w111, none, none, none, some w3068, none, none, none,
  none, none, some w264, some w168, some w1322, some w1143, some w10288, some w9402, none, none, none, none,
  none, some w752, some w169, none, some w11510, some w1603, none, none, none, none, none, none,
  some w862, some w174, none, some w1356, none, none, none, none, none, none, none, some w1053,
  some w2213, some w1389, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w5576, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7765,
  none, none, none, none, some w772, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w11162, some w12646,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w14748
]
private def group15_pathWords27 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361691126305, 0, 508219267105, 581519514145, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  517981943380, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630611745, 23211909921, 27182929953, 31763699745, 36344969761,
  40926266145, 45507564321, 0, 0, 14049315234, 18630611730, 23211909906, 0, 31763704194,
  36344969634, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 41381487939, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373871444, 36945606228, 41381487924, 45501986388, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 0, 41381487429, 45417138021, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 0, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 40837006695, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43628516409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1161197601, 0, 0, 0,
  0, 2557891361, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2586342964, 2726782260, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2726782265
]⟩

private def group15_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040075866919, group15_pathWords27, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 40
  validPaths := (show group15_pathWords27.checked 18040075866919 = true from checked_of_cells (cells := group15_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w797, some w627, some w721, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  none, some w97, some w62, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, some w758,
  none, none, none, none, none, none, none, some w81, none, some w325, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w1443, some w14, some w1688, some w4341, some w1575,
  some w80, some w141, none, none, some w183, some w51, some w15, some w1550, some w1619, some w1199, some w85, some w142,
  none, none, none, some w158, some w111, none, none, some w2150, some w3068, some w13241, none, none,
  none, none, some w264, some w168, some w1322, some w9311, some w10288, some w29935, none, none, none, none,
  none, some w752, some w169, some w284, some w282, some w1100, none, none, none, none, none, none,
  some w862, some w174, some w1175, some w1195, none, none, none, none, none, none, none, some w1053,
  some w2213, some w1389, none, none, none, none, none, none, none, none, some w6157, some w161,
  none, none, none, none, none, none, none, none, none, some w6962, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, some w3130, none, none, some w2165, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w7787, none, none, some w3815, none, none, none, none,
  none, none, none, none, none, some w7297
]
private def group15_pathWords28 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434926880545, 508219267105, 591149754145, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  0, 591146415700, 662249698900, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18583488289, 23211909921, 27173422881, 31763109921, 36946929441,
  40926266145, 45507564321, 0, 0, 14049315234, 18630613554, 23211909906, 27182930034, 31763704194,
  36946859634, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 36946011459, 41381487939, 45502391619, 0, 0, 0, 0, 23211909684,
  27793170740, 32373871444, 36946011444, 41381487924, 45502391604, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 36946650981, 41390606181, 45507285829, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 40921805910, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 40837006695, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 41393940264, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43827753609, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 1985231393,
  0, 0, 2739234593, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023367510, 0, 0, 2843874134, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843882855
]⟩

private def group15_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039002186535, group15_pathWords28, 3, [0, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group15_pathWords28.checked 18039002186535 = true from checked_of_cells (cells := group15_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w704, some w797, some w627, some w721, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w265, some w97, some w62, some w790, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, some w758,
  none, none, none, none, none, none, none, some w81, none, some w325, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w14, some w6902, some w5816, some w6136,
  some w80, some w7987, none, none, some w183, some w121, some w15, some w1550, some w1619, some w1199, some w85, some w204,
  none, none, none, some w158, some w111, none, none, some w2150, some w3068, some w13241, none, none,
  none, none, some w264, some w168, some w1374, some w1143, some w1403, some w9402, none, none, none, none,
  none, some w308, some w169, some w9310, some w11510, some w1100, none, none, none, none, none, none,
  some w336, some w174, some w1175, some w1356, none, none, none, none, none, none, none, some w385,
  some w2213, some w2028, none, none, none, none, none, none, none, none, some w6157, some w15451,
  none, none, none, none, none, none, none, none, none, some w5576, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2524,
  none, none, none, none, some w11143, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w11162, some w3817,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w14747
]
private def group15_pathWords29 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361691126305, 434926880545, 508219267105, 591149754145, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 591146415700, 662249698900, 728116573780, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 23211909921, 27182860065, 31763699745, 36830537505,
  40926266145, 45420472097, 0, 0, 14049315234, 18630611730, 23211909906, 27182930034, 31763704194,
  36946859634, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 36946011459, 41381487939, 45502391619, 0, 0, 0, 0, 23211909684,
  27793170740, 32373880404, 36945606228, 40921806420, 45501986388, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36946010949, 41381487429, 45507285829, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40921805910, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 40837006695, 45502121319, 0,
  0, 0, 0, 0, 0, 0, 0, 41393940264, 45420472104,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43628516409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1135183649, 0, 0, 0,
  0, 2470799137, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2586342964, 2844205364, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2725663801
]⟩

private def group15_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040075932199, group15_pathWords29, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group15_pathWords29.checked 18040075932199 = true from checked_of_cells (cells := group15_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w823, some w994, some w431, some w807, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w72, some w426, some w62, some w705, none, none, none, none, none, some w66, none, none,
  none, some w154, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w325, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w14, some w2668, some w5819, some w1286,
  some w80, some w2764, none, none, some w183, some w121, some w15, some w1725, some w1387, some w1573, some w85, some w204,
  none, none, none, some w158, some w111, none, some w2290, none, some w3068, none, none, none,
  none, none, some w264, some w168, some w1481, some w266, some w1239, some w1196, none, none, none, none,
  none, some w308, some w169, some w7375, some w1182, some w2128, none, none, none, none, none, none,
  some w336, some w174, some w7952, some w1356, none, none, none, none, none, none, none, some w5835,
  some w2213, some w11612, none, none, none, none, none, none, none, none, some w6496, some w161,
  none, none, none, none, none, none, none, none, none, some w5576, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7764,
  none, none, none, none, some w5501, some w6877, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w3380, some w2875,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w5503
]
private def group15_pathWords30 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361760323105, 434923674145, 517983196705, 581519514145, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517982987860, 591129704020, 662249698900, 728117618260, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 23211909921, 27182929953, 32366679585, 36946859553,
  40926266145, 43827755041, 0, 0, 14049315234, 18630611730, 23211909906, 27182729634, 32373949794,
  36344969634, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  32373892419, 0, 41381487939, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32366470740, 36946650708, 40922850900, 45507551540, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945949509, 40926057285, 45507552069, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41381475414, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36945941559, 40837006695, 45502321719, 0,
  0, 0, 0, 0, 0, 0, 0, 41379251064, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43628516409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1134065185, 0, 0, 0,
  0, 2587121185, 2838779425, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557878580, 2844222004, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739233417
]⟩

private def group15_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040075995687, group15_pathWords30, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group15_pathWords30.checked 18040075995687 = true from checked_of_cells (cells := group15_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w704, some w994, some w627, some w807, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w265, some w426, some w62, some w1191, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w325, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w14, some w2668, some w5816, some w526,
  some w80, some w2764, none, none, some w183, some w121, some w15, some w1725, some w1619, some w1573, some w85, some w204,
  none, none, none, some w158, some w111, none, none, none, some w3068, none, none, none,
  none, none, some w264, some w168, some w1374, some w1143, some w15320, some w9402, none, none, none, none,
  none, some w308, some w169, some w1218, some w11510, some w9403, none, none, none, none, none, none,
  some w336, some w174, some w7952, some w1356, none, none, none, none, none, none, none, some w385,
  some w2213, some w2028, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w5576, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6383,
  none, none, none, none, some w7809, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w11162, some w14836,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4549
]
private def group15_pathWords31 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361691126305, 434923674145, 508219267105, 581519514145, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 591129704020, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 23211909921, 27182929953, 31763699745, 36344969761,
  40926266145, 43827755041, 0, 0, 14049315234, 18630611730, 23211909906, 27182729634, 31763704194,
  36344969634, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 41381487939, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373880404, 36945606228, 41381475924, 45501986388, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945606501, 41381487429, 45501986661, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41381475414, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 40837006695, 45502121319, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43628516409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164146721, 0, 0, 0,
  0, 2587260961, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2586342964, 2843883092, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719180681
]⟩

private def group15_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040075997735, group15_pathWords31, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group15_pathWords31.checked 18040075997735 = true from checked_of_cells (cells := group15_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w823, none, some w431, some w807, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  some w72, none, some w215, some w4041, none, none, none, none, none, some w66, none, none,
  none, some w154, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w116, some w14, some w1761, some w2751, some w1286,
  some w80, some w141, none, none, some w183, some w121, some w15, none, some w1387, some w1573, some w85, some w142,
  none, none, none, some w158, some w111, none, some w2290, none, none, none, none, none,
  none, none, some w264, some w168, some w7893, some w18609, some w5566, some w1196, none, none, none, none,
  none, some w752, some w169, some w7903, some w1182, some w919, none, none, none, none, none, none,
  some w862, some w174, none, none, none, none, none, none, none, none, none, some w1053,
  some w167, some w7412, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  some w1106, none, none, none, none, some w11228, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w11069, none, none, none, none, some w2875,
  none, none, none, none, none, none, none, none, none, some w3520
]
private def group15_pathWords32 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361760323105, 0, 517983196705, 581519514145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  517982987860, 0, 661982312020, 728120824660, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630611745, 23211909921, 27182799393, 32373954081, 36946859553,
  40926266145, 45507564321, 0, 0, 14049315234, 18630611730, 23211909906, 0, 32373949794,
  36344969634, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 0,
  32373892419, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373892404, 36342240084, 40926057300, 45507551540, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 36342240069, 40926057285, 45507551541, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 43592726919, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 1450742561, 0, 0,
  0, 0, 2843956769, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1445632052, 0, 0, 0, 0, 2844222004, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222005
]⟩

private def group15_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040080059175, group15_pathWords32, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group15_pathWords32.checked 18040080059175 = true from checked_of_cells (cells := group15_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w704, none, some w853, some w807, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  some w265, none, some w215, some w419, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w116, some w14, some w1761, some w1901, some w526,
  some w80, some w141, none, none, some w183, some w121, some w15, none, some w1871, some w1573, some w85, some w142,
  none, none, none, some w158, some w111, none, none, none, none, none, none, none,
  none, none, some w264, some w168, some w1322, some w1143, some w1587, some w1130, none, none, none, none,
  none, some w752, some w169, none, some w1160, some w1110, none, none, none, none, none, none,
  some w862, some w174, none, none, none, none, none, none, none, none, none, some w1053,
  some w167, none, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, some w5479, none, some w295,
  none, none, none, none, none, some w244, none, none, none, some w1498, none, none,
  none, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3139
]
private def group15_pathWords33 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361691126305, 0, 508219136545, 581519514145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  517981943380, 0, 661982312020, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630611745, 23211909921, 27182799393, 31763700257, 36344969761,
  40926266145, 45507564321, 0, 0, 14049315234, 18630611730, 23211909906, 0, 31763696034,
  36344969634, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373871444, 36945606228, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 0, 41373894501, 43507091301, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714634801, 0, 1164411681, 0, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 1164411666, 0, 0,
  0, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844222772
]⟩

private def group15_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040080061223, group15_pathWords33, 3, [0, 1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group15_pathWords33.checked 18040080061223 = true from checked_of_cells (cells := group15_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w704, some w797, some w853, some w721, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w265, some w97, some w215, some w790, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, some w758,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w14, some w6902, some w1901, some w6136,
  some w80, some w7987, none, none, some w183, some w121, some w15, some w1550, some w1871, some w1199, some w85, some w204,
  none, none, none, some w158, some w111, none, none, some w2150, none, none, none, none,
  none, none, some w264, some w168, some w1374, some w1143, some w1403, some w9410, none, none, none, none,
  none, some w308, some w169, some w9310, some w1160, some w1100, none, none, none, none, none, none,
  some w336, some w174, some w1175, some w1875, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w5848, some w161,
  none, none, none, none, none, none, none, none, none, some w6167, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, some w250, some w11143, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14663, some w6069, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4319
]
private def group15_pathWords34 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361691126305, 434926880545, 508219136545, 591149754145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 591146415700, 661982312020, 728116573780, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 23211909921, 27182860065, 31763700257, 36830537505,
  40926266145, 45420472097, 0, 0, 14049315234, 18630611730, 23211909906, 27182930034, 31763696034,
  36946859634, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 36946011459, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373880404, 36945606228, 40921806420, 45507294804, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36946010949, 41373894501, 45507285829, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40921805910, 45507294294, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41380369464, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43610620809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  2271560481, 2470799137, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2309125684, 2585867860, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585867896
]⟩

private def group15_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040080126503, group15_pathWords34, 3, [0, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group15_pathWords34.checked 18040080126503 = true from checked_of_cells (cells := group15_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w994, some w853, some w807, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  none, some w426, some w215, some w419, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w116, some w14, some w1761, some w1901, some w526,
  some w80, some w141, none, none, some w183, some w121, some w15, some w1725, some w1871, some w1573, some w85, some w142,
  none, none, none, some w158, some w111, none, none, none, none, none, none, none,
  none, none, some w264, some w168, some w1322, some w1522, some w1226, some w1130, none, none, none, none,
  none, some w752, some w169, some w1218, some w1160, some w1110, none, none, none, none, none, none,
  some w862, some w174, none, none, none, none, none, none, none, none, none, some w1053,
  some w167, none, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, some w250, some w772, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6856, some w14706, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6861
]
private def group15_pathWords35 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434923674145, 508219136545, 581519514145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  0, 591129704020, 661982312020, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630611745, 23211909921, 27182799393, 31763700257, 36344969761,
  40926266145, 45507564321, 0, 0, 14049315234, 18630611730, 23211909906, 27182729634, 31763696034,
  36344969634, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373871444, 36945753684, 41373890132, 43507021396, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 36945606501, 41373894501, 43507091301, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  2271560481, 2557891361, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2309100372, 2586015316, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586007160
]⟩

private def group15_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040080188199, group15_pathWords35, 3, [0, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 34
  validPaths := (show group15_pathWords35.checked 18040080188199 = true from checked_of_cells (cells := group15_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w823, some w994, some w431, some w807, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w72, some w426, some w215, some w705, none, none, none, none, none, some w66, none, none,
  none, some w154, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w14, some w1761, some w5819, some w1286,
  some w80, some w8634, none, none, some w183, some w121, some w15, some w1725, some w1387, some w1573, some w85, some w204,
  none, none, none, some w158, some w111, none, some w2290, none, none, none, none, none,
  none, none, some w264, some w168, some w1481, some w266, some w1239, some w1196, none, none, none, none,
  none, some w308, some w169, some w7375, some w1182, some w2128, none, none, none, none, none, none,
  some w336, some w174, none, none, none, none, none, none, none, none, none, some w5835,
  some w167, some w7412, none, none, none, none, none, none, none, none, some w6496, some w161,
  none, none, none, none, none, none, none, none, none, some w6166, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, some w17448, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w1788, some w17569, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230
]
private def group15_pathWords36 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361760323105, 434923674145, 517983196705, 581519514145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517982987860, 591129704020, 661982312020, 728117618260, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 23211909921, 27182799393, 32366679585, 36946859553,
  40926266145, 45503239713, 0, 0, 14049315234, 18630611730, 23211909906, 27182729634, 32373949794,
  36344969634, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  32373892419, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32366470740, 36946650708, 40922850900, 45507551540, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945949509, 40926057285, 45507552069, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945941559, 41373877607, 43592726919, 0,
  0, 0, 0, 0, 0, 0, 0, 41379251064, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43592726409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 2016695841,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023366964, 2309121844, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671
]⟩

private def group15_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040080189991, group15_pathWords36, 3, [0, 3, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group15_pathWords36.checked 18040080189991 = true from checked_of_cells (cells := group15_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w704, some w994, some w853, some w807, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w265, some w426, some w215, some w419, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w14, some w1761, some w1901, some w526,
  some w80, some w449, none, none, some w183, some w121, some w15, some w1725, some w1871, some w1573, some w85, some w204,
  none, none, none, some w158, some w111, none, none, none, none, none, none, none,
  none, none, some w264, some w168, some w1374, some w1143, some w1226, some w1130, none, none, none, none,
  none, some w308, some w169, some w1218, some w1160, some w1110, none, none, none, none, none, none,
  some w336, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, some w250, some w5781, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w8421, some w6069, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4319
]
private def group15_pathWords37 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361691126305, 434923674145, 508219136545, 581519514145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 591129704020, 661982312020, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 23211909921, 27182799393, 31763700257, 36344969761,
  40926266145, 45507564593, 0, 0, 14049315234, 18630611730, 23211909906, 27182729634, 31763696034,
  36344969634, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373880404, 36945606228, 41373890132, 43507021396, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945606501, 41373894501, 43507091301, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  2271560481, 2557884961, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2309109332, 2585867860, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585867896
]⟩

private def group15_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040080192039, group15_pathWords37, 3, [0, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group15_pathWords37.checked 18040080192039 = true from checked_of_cells (cells := group15_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w3556, some w84, some w853, some w807, some w110, some w13, none, none,
  none, some w2, none, some w83, none, none, none, some w12, none, none, none, some w25,
  none, some w322, none, none, none, none, none, none, none, none, some w77, none,
  none, some w426, some w215, some w419, none, none, none, none, none, some w66, none, some w967,
  none, none, none, none, none, none, none, none, some w74, some w3435, some w898, some w4039,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w202, some w1216, some w1901, some w526,
  some w80, some w449, none, none, some w183, some w121, some w203, some w1232, some w1871, some w1573, some w85, some w204,
  none, none, none, some w158, some w1120, some w1789, none, none, none, none, none, none,
  none, none, some w264, some w168, none, some w1522, some w1226, some w1130, none, none, none, none,
  none, some w308, some w169, some w5833, some w6152, some w6163, none, none, none, none, none, none,
  some w336, some w174, some w8579, some w7964, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1703, none, some w250, some w6409, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3957, some w1670, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4318
]
private def group15_pathWords38 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371317053985, 434991899425, 508219136545, 581519514145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591129704020, 661982312020, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 591129692005, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129703510, 661982311510, 696113460310, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 22675039009, 27186991905, 31763700257, 36344969761,
  40926266145, 45507564593, 0, 0, 14049315234, 18630611730, 22675038994, 27186991890, 31763696034,
  36344969634, 40926266130, 45507564594, 0, 0, 0, 18630613539, 22675038739, 27186993699,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36945753684, 41373890132, 43507021396, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945606469, 41373894469, 43507091269, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373889622, 43507020886, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699185441, 0,
  2271560481, 2557753889, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309108822, 2585867350, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585867384
]⟩

private def group15_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040080450087, group15_pathWords38, 3, [0, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group15_pathWords38.checked 18040080450087 = true from checked_of_cells (cells := group15_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w19495, none, some w1592, some w614, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, some w419, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w9233, some w275, some w1375,
  some w79, some w41, none, none, some w17, some w121, some w15, none, some w289, none, none, some w456,
  none, none, none, some w158, some w111, some w18340, some w1158, some w2170, some w16, some w92, none, none,
  none, none, some w156, some w406, some w1705, none, none, some w1036, none, none, none, none,
  none, some w191, some w21, none, none, some w1110, none, none, none, none, none, none,
  some w222, some w23, some w2894, some w1069, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1411, none, none, some w193, some w4977, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group15_pathWords39 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444617369905, 0, 581519452465, 654820256305,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27788585521, 31768290081, 36344965681,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 31768290066,
  0, 0, 43914847554, 0, 0, 0, 18630613539, 23211909651, 27788585619,
  31768289811, 36344965779, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27256303908, 31768260900, 0, 0, 43546867284, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 39479171190, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1703519009, 0,
  0, 2557891617, 2744669217, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group15_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040105222679, group15_pathWords39, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group15_pathWords39.checked 18040105222679 = true from checked_of_cells (cells := group15_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w5609, some w853, some w807, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  some w633, none, some w215, some w419, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w812, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w116, some w14, some w3830, some w275, some w526,
  some w80, some w141, none, none, some w183, some w121, some w15, some w6458, some w289, some w1573, some w85, some w142,
  none, none, none, some w158, some w111, none, some w1158, none, none, none, none, none,
  none, none, some w264, some w1571, some w2256, none, some w1587, some w1130, none, none, none, none,
  none, some w752, some w169, none, some w1160, some w1110, none, none, none, none, none, none,
  some w862, some w174, some w7399, some w1793, none, none, none, none, none, none, none, some w1053,
  some w167, some w6162, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w772, some w1538, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w3133, some w3139,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4124
]
private def group15_pathWords40 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444617431585, 508219136545, 581519514145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  508292636980, 0, 661982312020, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630611745, 23211909921, 27788589601, 31768290081, 36344969761,
  40926266145, 45507564321, 0, 0, 14049315234, 18630611730, 23211909906, 27788589474, 31768290066,
  36344969634, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 0,
  31768289811, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27256299828, 31768289844, 0, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 0, 41373894501, 43507091301, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 41373882486, 43506751606, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 43507090791, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891361, 2844082977, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2587391572, 2844222772, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719171977
]⟩

private def group15_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040113611559, group15_pathWords40, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group15_pathWords40.checked 18040113611559 = true from checked_of_cells (cells := group15_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, none, some w7461, some w807, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  some w6553, none, some w215, some w419, none, none, none, none, none, some w66, some w1557, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1716, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1844, some w2116, some w116, some w14, some w1761, some w6918, some w526,
  some w80, some w1334, none, none, some w183, some w121, some w15, none, some w12933, some w1573, some w85, some w1358,
  none, none, none, some w1431, some w111, none, none, none, none, none, none, none,
  none, none, some w1968, some w168, some w2389, none, some w1587, some w1130, none, none, none, none,
  none, some w752, some w9257, none, some w1160, some w1110, none, none, none, none, none, none,
  some w862, some w174, none, none, none, none, none, none, none, none, none, some w1053,
  some w167, some w2548, none, none, none, none, none, none, none, none, some w1904, some w161,
  none, none, none, none, none, none, none, none, none, some w1998, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, some w1499, none, some w2430, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w1788, none, some w3133, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w14705
]
private def group15_pathWords41 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 0, 517095004705, 581519514145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  509115241300, 0, 661982312020, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 509115241285, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982041735, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434087473, 14049384993, 18630611745, 23211909921, 27182799393, 32318437921, 36344969761,
  40926266145, 45506446113, 0, 0, 14049315234, 18630611730, 23211909906, 0, 32318437794,
  36344969634, 40926266130, 45506446098, 0, 0, 0, 18631729683, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23229767988,
  27793170740, 31819702580, 0, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 27793170741, 31819702581, 0, 41373894501, 43507091301, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 43506751111, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877608, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751113, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 2019902241,
  0, 2556773153, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023366964, 0, 2587391572, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2585867623
]⟩

private def group15_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040147165991, group15_pathWords41, 3, [0, 3, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group15_pathWords41.checked 18040147165991 = true from checked_of_cells (cells := group15_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w5609, some w7461, some w807, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w633, none, none, some w419, none, none, none, none, none, some w66, some w1557, none,
  none, none, none, none, none, none, none, none, some w74, none, some w812, none,
  none, none, none, none, none, none, none, some w81, some w7490, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1844, some w2116, some w116, some w14, some w3830, some w275, some w526,
  some w80, some w1334, none, none, some w183, some w121, some w15, some w6458, some w289, some w1573, some w85, some w1358,
  none, none, none, some w1431, some w111, none, some w1158, none, none, none, none, none,
  none, none, some w1968, some w1571, some w2389, none, none, some w1036, none, none, none, none,
  none, some w2332, some w169, none, none, some w1110, none, none, none, none, none, none,
  some w336, some w174, some w3287, some w1793, none, none, none, none, none, none, none, some w385,
  some w167, some w6162, none, none, none, none, none, none, none, none, some w1904, some w161,
  none, none, none, none, none, none, none, none, none, some w1998, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1895, some w1499, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4750
]
private def group15_pathWords42 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444617431585, 517095004705, 581519514145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  508292636980, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 509115241285, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982042215, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434087473, 14049384993, 18630611745, 23211909921, 27788589601, 31768290081, 36344969761,
  40926266145, 45506446113, 0, 0, 14049315234, 18630611730, 23211909906, 27788589474, 31768290066,
  36344969634, 40926266130, 45506446098, 0, 0, 0, 18631729683, 23211909651, 0,
  31768289811, 0, 0, 0, 0, 0, 0, 0, 23229767988,
  27256299828, 31819702580, 0, 0, 43546867284, 0, 0, 0, 0,
  0, 28078904133, 32373871429, 0, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41376045174, 43506751606, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43507090791, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877608, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751113, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1736786721, 2019902241,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371862
]⟩

private def group15_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040172331559, group15_pathWords42, 3, [0, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group15_pathWords42.checked 18040172331559 = true from checked_of_cells (cells := group15_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w4835, none, none, none, some w1733, some w13421, some w13, none, none,
  none, none, none, none, none, some w3308, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w9501, none, none, none, none, some w77, some w490,
  none, none, none, some w32762, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w325, none, none,
  none, none, none, none, none, none, some w94, some w1406, none, none, none, none,
  none, none, none, none, none, some w32420, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w209, some w1282, none, some w12908, some w11413,
  some w80, some w141, none, none, some w1898, some w10117, none, none, some w27200, some w11412, some w85, some w142,
  none, none, none, some w678, some w111, none, none, none, some w13066, some w29690, none, none,
  none, none, some w2593, some w168, some w1322, none, some w28246, some w29691, none, none, none, none,
  none, some w752, some w169, none, none, some w6964, none, none, none, none, none, none,
  some w862, some w174, none, some w1356, none, none, none, none, none, none, none, some w1053,
  some w2213, some w1389, none, none, none, none, none, none, none, none, some w1129, some w6180,
  none, none, none, none, none, none, none, none, none, some w29104, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17216, some w7763,
  none, none, none, none, none, some w25029, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w5764, none, none, none, none,
  none, some w25030, none, none, none, none, none, none, none, none, none, some w12646
]
private def group15_pathWords43 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 289213553185, 0, 0, 0, 581519485585, 662103807025,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 581519481250,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 726160336195, 0, 0, 0, 0, 371390554420, 444690731860,
  0, 0, 0, 726160336180, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 726154892920, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 698056262425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630613537, 23211909681, 0, 31763671185, 36344900241,
  40926266145, 45507564321, 0, 0, 14049315090, 18075846930, 0, 0, 31763667330,
  36344895906, 40926266130, 45507564306, 0, 0, 0, 18630611235, 23211909651, 0,
  0, 0, 38965568835, 45385021011, 0, 0, 0, 0, 23211872820,
  27793170740, 32373871444, 0, 38965568820, 45385021012, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 0, 0, 45385680741, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 0, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 40837006695, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 45384685176,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43628516121, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 878082081, 1129740321, 0, 0, 0,
  0, 0, 2726782257, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164411411, 0,
  0, 0, 0, 0, 2726782275, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2726782260
]⟩

private def group15_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17764392649511, group15_pathWords43, 3, [0, 2, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group15_pathWords43.checked 17764392649511 = true from checked_of_cells (cells := group15_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w823, none, some w431, some w1733, some w485, some w13, none, none,
  none, some w2, none, none, none, some w1559, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w9501, none, none, none, none, some w77, none,
  some w72, none, some w62, some w3735, none, none, none, none, none, some w66, none, some w11705,
  none, some w154, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w325, none, none,
  none, none, none, none, none, none, some w94, some w1406, none, none, none, none,
  none, none, none, none, none, some w6224, none, none, none, none, none, none,
  none, none, none, none, none, some w2591, none, some w1501, some w14, some w2668, some w12908, some w1286,
  some w80, some w2764, none, none, some w1898, some w683, some w15, none, some w4151, none, some w85, some w204,
  none, none, none, some w678, some w111, none, some w12935, none, some w13066, none, none, none,
  none, none, some w2593, some w168, some w4583, some w11408, some w6487, some w1196, none, none, none, none,
  none, some w3393, some w169, none, some w1182, some w2128, none, none, none, none, none, none,
  some w3400, some w174, none, some w1356, none, none, none, none, none, none, none, some w2811,
  some w2213, some w2349, none, none, none, none, none, none, none, none, some w2761, some w29698,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, none, none, none, some w5501, some w1815, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w3380, some w2875,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25149
]
private def group15_pathWords44 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361760323105, 0, 517983196705, 581519485585, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 581519517970,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 726160336195, 0, 0, 0, 0, 371390554420, 0,
  517982987860, 0, 662249698900, 726170891860, 0, 0, 0, 0, 0,
  444690731845, 0, 581475832645, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 726154892920, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701244080665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9468016785, 0, 18162939425, 23211909921, 27182929953, 31763671185, 36946859553,
  40926266145, 43827755041, 0, 0, 14049315090, 18630611250, 23211909906, 0, 31763704082,
  0, 40926266130, 45507564594, 0, 0, 0, 18630611235, 23211909651, 0,
  32364455235, 0, 38965568835, 0, 0, 0, 0, 0, 23211872820,
  27793170740, 32364504660, 36342239540, 38976124500, 45507551540, 0, 0, 0, 0,
  0, 27792581445, 32373871429, 0, 40926057285, 45507552069, 0, 0, 0,
  0, 0, 0, 32364442710, 36945605718, 0, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36794746215, 40837006695, 45384680807, 0,
  0, 0, 0, 0, 0, 0, 0, 38960125560, 45385799208,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 0, 0,
  0, 2587121185, 2844222001, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557878580, 2844222004, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739233305
]⟩

private def group15_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039270558247, group15_pathWords44, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group15_pathWords44.checked 18039270558247 = true from checked_of_cells (cells := group15_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w704, none, some w627, some w1733, some w485, some w13, none, none,
  none, some w2, none, none, none, some w1559, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w9501, none, none, none, none, some w77, none,
  some w265, none, some w62, some w3735, none, none, none, none, none, some w66, none, none,
  none, some w32761, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w325, none, none,
  none, none, none, none, none, none, some w94, some w1406, none, none, none, none,
  none, none, none, none, none, some w6224, none, none, none, none, none, none,
  none, none, none, none, none, some w2591, none, some w1519, some w14, some w2668, some w12908, some w526,
  some w80, some w2764, none, none, some w1898, some w683, some w15, none, some w4151, none, some w85, some w204,
  none, none, none, some w678, some w111, none, none, none, some w13066, none, none, none,
  none, none, some w2593, some w168, some w4788, some w1143, some w6487, some w29689, none, none, none, none,
  none, some w3393, some w169, none, some w28245, some w6964, none, none, none, none, none, none,
  some w3400, some w174, none, some w1356, none, none, none, none, none, none, none, some w2811,
  some w2213, some w2349, none, none, none, none, none, none, none, none, some w2761, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, none, none, none, some w7809, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w24512, some w11208,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25191
]
private def group15_pathWords45 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361691126305, 0, 508219267105, 581519485585, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 581519517970,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 726160336195, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 0, 662249698900, 726170891860, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 726160335685, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 726154892920, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701244080665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9468016785, 0, 18626549793, 23211909921, 27182929953, 31763671185, 36344969761,
  40926266145, 43827755041, 0, 0, 14049315090, 18630611250, 23211909906, 0, 31763704082,
  0, 40926266130, 45507564594, 0, 0, 0, 18630611235, 23211909651, 0,
  0, 0, 38965568835, 0, 0, 0, 0, 0, 23211872820,
  27793170740, 32364443220, 36945606228, 38976124500, 45385020980, 0, 0, 0, 0,
  0, 27792581445, 32373871429, 0, 38965568325, 45385680741, 0, 0, 0,
  0, 0, 0, 32364442710, 36945605718, 0, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36794746215, 40837006695, 45384680807, 0,
  0, 0, 0, 0, 0, 0, 0, 38960125560, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 0, 0,
  0, 2587260961, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2435348020, 2836543060, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2741469721
]⟩

private def group15_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039270560295, group15_pathWords45, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group15_pathWords45.checked 18039270560295 = true from checked_of_cells (cells := group15_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w132, some w1328, none, some w13, none, none,
  none, some w2, some w10386, none, some w131, some w1559, none, some w12, none, none, none, none,
  some w5881, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w461, none, none, none, none, none, some w4, none, none,
  some w196, some w1425, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w3445, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w245, some w1108, some w27776,
  some w80, some w41, none, none, some w1898, some w121, some w15, some w258, some w1157, some w27780, some w85, some w204,
  none, none, none, some w678, some w9219, some w8493, some w5540, some w27775, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, none, some w1746, none, none, none, none,
  none, some w191, some w21, none, some w3065, some w734, none, none, none, none, none, none,
  some w222, some w23, some w882, some w5581, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w24026, some w1021, none, some w1760, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7267, none, some w351, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group15_pathWords46 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 508224447265, 581519424145, 0,
  728121033505, 0, 0, 0, 298089816850, 371384887570, 0, 508224447250, 581519517970,
  0, 728121033490, 0, 0, 0, 0, 371384785315, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 726673950565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700643296615, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27188110113, 31764026145, 36344963985,
  40926266145, 45507564577, 0, 0, 14049315090, 18630611730, 23211909906, 27188110098, 31764026130,
  36344969490, 40926266130, 45507564594, 0, 0, 0, 18630611235, 23211872835, 27787401635,
  31764025635, 36344963475, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 43781748308, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 39479183205, 43774150501, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390590070, 43790206038, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1985231122, 2271560466, 0, 2844222786, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2299676007, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group15_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902917927479, group15_pathWords46, 3, [1, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group15_pathWords46.checked 17902917927479 = true from checked_of_cells (cells := group15_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells47 : List (Option (WordWitness 10)) := [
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
  none, none, none, none, none, none, none, none, none, none, none, some w23585,
  none, none, some w3955, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515
]
private def group15_pathWords47 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 0, 1215707681, 0, 0, 2017813281,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044
]⟩

private def group15_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039014707735, group15_pathWords47, 3, [0, 3, 6]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group15_pathWords47.checked 18039014707735 = true from checked_of_cells (cells := group15_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells48 : List (Option (WordWitness 10)) := [
  none, none, some w166, some w697, none, none, some w8029, none, none, some w2469, none, none,
  some w19343, none, some w13300, some w19466, none, some w2999, none, some w50, none, none, none, some w25,
  some w15531, some w1527, some w921, some w2837, none, some w56, none, none, none, none, some w5058, none,
  none, some w9460, none, some w419, none, none, none, none, none, some w4841, none, none,
  some w19784, some w19850, none, none, none, none, none, none, some w4853, none, some w19786, some w11756,
  none, none, none, none, none, none, none, some w4856, none, some w5366, none, none,
  none, none, none, none, none, none, some w19785, some w19932, none, none, none, none,
  none, none, none, none, none, some w19847, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, none, some w116, some w1282, some w11319, some w1108, none,
  none, none, none, none, some w613, some w121, some w18196, some w5249, some w1157, none, some w124, some w88,
  none, none, none, some w158, some w111, some w1373, some w2020, none, some w123, some w93, none, none,
  none, none, some w656, some w5537, none, some w4595, some w11505, some w4623, none, none, none, none,
  none, some w773, some w5548, some w10232, some w18932, some w11558, none, none, none, none, none, none,
  some w832, some w5834, some w18810, some w19052, none, none, none, none, none, none, none, some w870,
  some w6495, some w795, none, none, none, none, none, none, none, none, some w18809, some w19051,
  none, none, none, none, none, none, none, none, none, some w9370, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w9990, none, none, none, some w24977, none, none,
  none, none, none, none, none, none, none, some w2383
]
private def group15_pathWords48 : PathTable 10 := ⟨#[
  0, 0, 217592587585, 298089816625, 0, 0, 508224447025, 0, 0,
  696749876545, 0, 0, 212438649250, 0, 371384727970, 435007076770, 0, 581519358370,
  0, 728121033010, 0, 0, 0, 298089816595, 371267770915, 434890119715, 508224446995,
  581519354515, 0, 728121032995, 0, 0, 0, 0, 371390554900, 0,
  0, 591131670100, 0, 696113460820, 0, 0, 0, 0, 0,
  444690739525, 0, 0, 662013511525, 696749660005, 0, 0, 0, 0,
  0, 0, 517982065750, 0, 662013707350, 696749855830, 0, 0, 0,
  0, 0, 0, 0, 591131657575, 0, 696113448295, 0, 0,
  0, 0, 0, 0, 0, 0, 662013699400, 726689867080, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696614540425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 0, 18630611745, 23211909681, 27188109873, 31764026145, 0,
  0, 0, 0, 0, 15442793490, 18630611730, 23204235570, 27180632370, 31764026130,
  0, 40926265650, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27188109843,
  31764027939, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793171220, 0, 36828182100, 41375856212, 45418116692, 0, 0, 0, 0,
  0, 27792712005, 32373879109, 36945729381, 41375856709, 43546865989, 0, 0, 0,
  0, 0, 0, 32366531670, 36945728598, 39495107670, 43538416726, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41375843687, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39495099720, 43538408776,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43511075977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737044293, 0, 0, 0, 2721151045, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2838631510
]⟩

private def group15_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17765210571279, group15_pathWords48, 3, [4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group15_pathWords48.checked 17765210571279 = true from checked_of_cells (cells := group15_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w13302, none, some w132, some w1592, some w614, some w117, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, some w25,
  none, none, some w921, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w659, none, none, none, none, none, some w4, none, none,
  some w196, some w1425, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w1163, some w5918, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w245, some w1108, some w1375,
  some w79, some w41, none, none, some w17, some w121, some w15, some w258, some w1157, none, none, some w456,
  none, none, none, some w158, some w111, some w1373, some w2020, some w2170, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, some w1345, some w326, none, none, none, none,
  none, some w191, some w21, none, some w282, some w1603, none, none, none, none, none, none,
  some w222, some w23, some w1623, some w7984, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1916, none, none, none, some w4120, some w2802,
  none, none, none, none, none, none, none, none, some w7808, some w17885, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4757
]
private def group15_pathWords49 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371384822065, 0, 508224447265, 581519452465, 654820256305,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 508224446995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 726673950565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249686375, 726674195815, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27188110113, 31764026145, 36344965681,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 27188110098, 31764026130,
  0, 0, 43914847554, 0, 0, 0, 18630613539, 23211909651, 27188109843,
  31764027939, 36344965779, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 39479440980, 43774408276, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390605398, 45417137238, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742564, 0, 0, 0, 2468902484, 2737337940, 0, 0, 0,
  0, 0, 0, 0, 0, 2586912837, 2838571077, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2722457481
]⟩

private def group15_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040092639767, group15_pathWords49, 3, [3, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group15_pathWords49.checked 18040092639767 = true from checked_of_cells (cells := group15_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w883, some w3177, some w697, none, some w7446, none, some w8048, none, some w208, none, none,
  none, none, none, none, none, none, none, some w207, none, none, none, some w25,
  none, some w322, none, some w255, none, none, none, none, none, none, some w11648, some w30509,
  some w265, some w7469, none, some w32353, none, none, none, none, none, some w10393, none, some w1059,
  none, some w1934, none, none, none, none, none, none, none, some w31351, none, none,
  none, none, none, none, none, none, none, some w798, none, some w2229, none, none,
  none, none, none, none, none, none, some w1511, some w32354, none, none, none, none,
  none, none, none, none, none, some w1779, none, none, none, none, none, none,
  none, none, none, none, none, none, some w25981, some w18152, none, some w2251, none, some w27958,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1052, none, some w15027, none, some w15167, none, none, none, none,
  none, none, none, some w26623, none, some w1143, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w27689, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17221, some w11059,
  none, some w23876, none, some w4751, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9099, none, some w8390, none, some w14630,
  none, none, none, none, none, none, none, some w23800, none, some w8421, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w24272
]
private def group15_pathWords50 : PathTable 10 := ⟨#[
  0, 182946387505, 233345423905, 298089816625, 0, 434991899185, 0, 581519909425, 0,
  728118944545, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728118944530, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  581519909395, 0, 0, 0, 0, 0, 0, 370192062580, 425514862420,
  517981943380, 591129700180, 0, 696110119060, 0, 0, 0, 0, 0,
  425514862405, 0, 591129700165, 0, 696110254405, 0, 0, 0, 0,
  0, 0, 0, 581239972150, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129699655, 0, 696110107015, 0, 0,
  0, 0, 0, 0, 0, 0, 661982172280, 696110240920, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696110106505,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 14618499617, 19737699105, 0, 27186993697, 0, 36850459425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 18648506899, 0, 27737563667,
  0, 36327498259, 0, 0, 0, 0, 0, 0, 0,
  26619774804, 0, 36945606228, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36315996470, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 911514145, 1233609505, 0, 1733597729, 0,
  2269471521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1200202259, 0,
  1699324435, 0, 2269749779, 0, 0, 0, 0, 0, 0,
  0, 1663735924, 0, 2309109332, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2269749814
]⟩

private def group15_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17766268293639, group15_pathWords50, 2, [0, 2, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group15_pathWords50.checked 17766268293639 = true from checked_of_cells (cells := group15_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1228, none, some w132, some w70, none, some w13, none, none,
  none, some w2, some w1227, none, some w131, some w69, none, some w12, none, none, none, none,
  some w5881, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w461, none, none, none, none, none, some w4, none, none,
  some w196, some w7505, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w3445, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w2591, some w1739, some w139, some w1156, some w2147, some w320, some w1818,
  some w80, some w41, none, none, some w1898, some w683, some w1174, some w2146, some w328, some w5826, some w85, some w204,
  none, none, none, some w678, some w280, some w8493, some w5540, some w5553, some w16, some w92, none, none,
  none, none, some w1320, some w22, none, none, none, some w1746, none, none, none, none,
  none, some w1479, some w21, none, some w11459, some w734, none, none, none, none, none, none,
  some w1502, some w23, some w882, some w5581, none, none, none, none, none, none, none, some w1467,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w1505, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w9999, some w1021, none, some w1760, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7267, none, some w351, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group15_pathWords51 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371385279265, 0, 508224447265, 581519909665, 0,
  728121033505, 0, 0, 0, 298089816850, 371385279250, 0, 508224447250, 581519909650,
  0, 728121033490, 0, 0, 0, 0, 371384785315, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 726170634085, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700643296615, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9468016785, 13494548625, 18630613553, 23211885345, 27787895585, 31764095777, 36344994353,
  40926266145, 45507564577, 0, 0, 14049315090, 18630611250, 23211885330, 27787895570, 31764095762,
  36344992050, 40926266130, 45507564594, 0, 0, 0, 18630611235, 23211885075, 27787401635,
  31764025635, 36344992035, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 0, 0, 0, 43781748308, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 0, 38975866725, 43774150501, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 41390590070, 43790206038, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2018091794, 2271560466, 0, 2844222786, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2299676007, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group15_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903991669303, group15_pathWords51, 3, [1, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group15_pathWords51.checked 17903991669303 = true from checked_of_cells (cells := group15_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w2129, some w3076, some w3, some w30409, some w84, some w3081, some w70, some w13402, some w616, none, none,
  none, some w2, none, some w83, none, some w69, none, some w615, none, none, none, some w25,
  none, some w322, none, some w255, none, none, none, none, none, none, some w13299, none,
  none, none, some w215, some w419, none, none, none, none, none, some w13330, none, some w31251,
  none, some w8080, none, none, none, none, none, none, some w13345, none, some w898, some w4039,
  none, none, none, none, none, none, none, some w13362, none, some w1753, none, none,
  none, none, none, none, none, none, none, some w4654, none, none, none, none,
  none, none, none, none, none, some w672, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w7315, some w1216, some w1995, some w1323,
  some w1980, some w15457, none, none, some w12770, some w121, some w7314, some w1232, some w2119, some w1333, some w1997, some w3689,
  none, none, none, some w158, some w8478, some w1789, some w1432, some w2542, none, none, none, none,
  none, none, some w18203, some w18335, none, none, some w1587, some w1130, none, none, none, none,
  none, some w18337, some w18465, some w27549, some w6152, some w6163, none, none, none, none, none, none,
  some w15095, some w12969, some w7951, some w7964, none, none, none, none, none, none, none, some w15149,
  none, some w6507, none, none, none, none, none, none, none, none, none, some w15375,
  none, none, none, none, none, none, none, none, none, some w11557, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1703, none, none, some w24586, some w8452, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w24855, some w17749, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4553
]
private def group15_pathWords52 : PathTable 10 := ⟨#[
  0, 182877321265, 242503424545, 298089816865, 371323320865, 434991899425, 508225403425, 581519909665, 637105879585,
  727013884705, 0, 0, 0, 298089816850, 0, 434991899410, 0, 581519909650,
  0, 727013884690, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  581519909395, 0, 0, 0, 0, 0, 0, 371383675540, 0,
  0, 0, 661982312020, 696113460820, 0, 0, 0, 0, 0,
  444580669765, 0, 562953799525, 0, 696112465765, 0, 0, 0, 0,
  0, 0, 516220949590, 0, 661982311510, 696113460310, 0, 0, 0,
  0, 0, 0, 0, 562953799015, 0, 696112465255, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 696113190520, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696112342345,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 23207707425, 27186991905, 31764087585, 36344992545,
  39819117345, 45438367793, 0, 0, 15156464034, 18630611730, 23207707410, 27186991890, 31764087570,
  36344992530, 39819117330, 45438367794, 0, 0, 0, 18630613539, 23207715347, 27186993699,
  31764095507, 36344994339, 0, 0, 0, 0, 0, 0, 23211485844,
  27786291860, 0, 0, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 27786389829, 32263809349, 35209693029, 41373894469, 43507091269, 0, 0, 0,
  0, 0, 0, 32265376854, 35184612438, 41376314454, 43507020886, 0, 0,
  0, 0, 0, 0, 0, 35209692519, 0, 43507074407, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43546596984,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43545748809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699185441, 0,
  0, 2490907169, 2840036129, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2587391062, 2721608790, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2743559497
]⟩

private def group15_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18042227802631, group15_pathWords52, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group15_pathWords52.checked 18042227802631 = true from checked_of_cells (cells := group15_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w2129, some w3076, some w3, none, some w30671, some w3081, some w70, some w13402, some w616, none, none,
  none, some w2, none, none, none, some w69, none, some w615, none, none, none, some w25,
  none, none, none, some w255, none, none, none, none, none, none, some w13299, some w30595,
  none, none, some w215, some w419, none, none, none, none, none, some w13330, none, none,
  none, none, none, none, none, none, none, none, some w13345, some w31250, none, some w32363,
  none, none, none, none, none, none, none, some w13362, none, some w1753, none, none,
  none, none, none, none, none, none, none, some w4654, none, none, none, none,
  none, none, none, none, none, some w672, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w18327, some w1995, some w1323,
  none, some w19249, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w15095, some w12969, none, some w11548, none, none, none, none, none, none, none, some w27541,
  none, some w29007, none, none, none, none, none, none, none, none, none, some w29010,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w9108, some w23985, some w10014, none, some w25573, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w24092, some w17497, none, some w17738, none, none, none, none,
  none, none, none, some w24207, none, some w24947, none, none, none, none, none, none,
  none, none, none, some w24999
]
private def group15_pathWords53 : PathTable 10 := ⟨#[
  0, 182877321265, 242503424545, 298089816865, 0, 443800893985, 508225403425, 581519909665, 637105879585,
  727013884705, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 727013884690, 0, 0, 0, 298089816595, 0, 0, 0,
  581519909395, 0, 0, 0, 0, 0, 0, 371383675540, 435808184980,
  0, 0, 661982312020, 696113460820, 0, 0, 0, 0, 0,
  444580669765, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 516220949590, 562953799030, 0, 696112465270, 0, 0, 0,
  0, 0, 0, 0, 562953799015, 0, 696112465255, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 696113190520, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696112342345,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 27737555745, 31764087585, 36344992545,
  0, 45438436129, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32265376854, 35184612438, 0, 43507029078, 0, 0,
  0, 0, 0, 0, 0, 35184612439, 0, 43507029079, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43507074424,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699316513, 1967751969,
  2270466849, 0, 2839902257, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2017104982, 2200605782, 0, 2719192150, 0,
  0, 0, 0, 0, 0, 0, 2200605783, 0, 2719192151,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2721662328
]⟩

private def group15_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18042228064775, group15_pathWords53, 2, [0, 5, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group15_pathWords53.checked 18042228064775 = true from checked_of_cells (cells := group15_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w9419, none, some w8029, some w807, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  some w5603, none, some w921, some w255, none, some w0, none, none, none, none, some w77, none,
  none, none, none, some w419, none, none, none, none, none, some w66, none, none,
  some w1910, some w1425, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w5366, none, none,
  none, none, none, none, none, none, some w94, some w89, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1156, some w12871, some w1108, some w1323,
  some w80, some w41, none, none, some w183, some w121, some w1174, none, some w1157, some w1333, some w85, some w204,
  none, none, none, some w158, some w280, some w7870, some w1432, some w2542, some w16, some w92, none, none,
  none, none, some w156, some w168, none, none, none, some w1036, none, none, none, none,
  none, some w191, some w169, none, some w3065, some w19223, none, none, none, none, none, none,
  some w222, some w174, some w3678, some w7410, none, none, none, none, none, none, none, some w272,
  some w167, some w187, none, none, none, none, none, none, none, none, some w347, some w8620,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14591, some w1223,
  none, some w5795, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2244, none, some w12703, none, none, none, none, none, none,
  none, none, none, some w1595
]
private def group15_pathWords54 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 371384883745, 0, 508224447025, 581519514145, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 371385278995, 0, 508224446995,
  581519909395, 0, 728121033235, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 661982054245, 726673950565, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696113448295, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211885345, 27787500065, 31764026145, 36344992545,
  40926266145, 45507564577, 0, 0, 14049315234, 18630611730, 23211885330, 0, 31764026130,
  36344992530, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211885075, 27787895315,
  31764095507, 36344994339, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793170740, 0, 0, 0, 43546867284, 0, 0, 0, 0,
  0, 27792708165, 32373871429, 0, 39479183205, 45418317669, 0, 0, 0,
  0, 0, 0, 32366470230, 36945605718, 41373878390, 43507090518, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41373877607, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 45418305144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2018091539, 2271560211, 0, 2844222787, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2301773159, 0, 2838644071,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2721339000
]⟩

private def group15_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17767358022199, group15_pathWords54, 3, [2, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group15_pathWords54.checked 17767358022199 = true from checked_of_cells (cells := group15_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w597, some w1651, some w3, none, some w299, some w15581, some w70, some w31791, some w19887, none, none,
  none, some w2, none, some w298, none, some w69, none, none, none, none, none, some w25,
  none, some w1075, none, some w255, none, some w1547, none, none, none, none, some w8009, none,
  some w15584, none, some w62, some w659, none, none, none, none, none, some w8020, none, none,
  none, none, none, none, none, none, none, none, some w8032, none, none, some w15709,
  none, none, none, none, none, none, none, some w8045, none, some w1279, none, none,
  none, none, none, none, none, none, none, some w4654, none, none, none, none,
  none, none, none, none, none, some w306, none, none, none, none, none, none,
  none, none, none, none, none, some w11246, some w18057, some w116, some w14, some w6906, some w320, some w1323,
  some w6937, some w5048, none, none, some w4767, some w121, some w15, some w6905, some w328, some w1333, none, some w29376,
  none, none, none, some w158, some w111, some w12873, some w2289, some w2542, some w4799, some w10351, none, none,
  none, none, some w26477, some w15015, some w27212, none, some w1345, some w326, none, none, none, none,
  none, some w26844, some w9260, none, some w282, some w1603, none, none, none, none, none, none,
  some w27289, some w7898, none, some w4009, none, none, none, none, none, none, none, some w27520,
  some w18946, some w6507, none, none, none, none, none, none, none, none, none, some w15375,
  none, none, none, none, none, none, none, none, none, some w2301, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, none, none, none, some w24581, some w25225, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4120, some w2802,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25031
]
private def group15_pathWords55 : PathTable 10 := ⟨#[
  0, 173783947825, 251596797985, 298089816865, 0, 444617827105, 508225399345, 581519909665, 637105875505,
  702568364065, 0, 0, 0, 298089816850, 0, 444617827090, 0, 581519909650,
  0, 0, 0, 0, 0, 298089816595, 0, 444617826835, 0,
  581519909395, 0, 727013884435, 0, 0, 0, 0, 371382631060, 0,
  508284713620, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444563958085, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 515953562710, 0, 0, 696113191030, 0, 0, 0,
  0, 0, 0, 0, 558675608935, 0, 700390655335, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 696113190520, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700390532425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10861496625, 15373596705, 18630611745, 23211909921, 27788612385, 31764095777, 36344992545,
  39819117105, 45438367777, 0, 0, 15724799874, 18630611730, 23211909906, 27788612370, 31764095762,
  36344992530, 0, 43910522754, 0, 0, 0, 18630613539, 23211909651, 27788614179,
  31764087315, 36344994339, 39819117075, 45438367779, 0, 0, 0, 0, 23211414420,
  27248376468, 31767794580, 0, 39479440980, 43774408276, 0, 0, 0, 0,
  0, 27785247045, 32247097669, 0, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 32247092310, 34917225558, 0, 43774415958, 0, 0,
  0, 0, 0, 0, 0, 34917139815, 41390605671, 43507074407, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43546596984,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43797407049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 0, 0,
  0, 2488694817, 2744408097, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2468902484, 2737337940, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2726782281
]⟩

private def group15_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18042256900615, group15_pathWords55, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group15_pathWords55.checked 18042256900615 = true from checked_of_cells (cells := group15_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w937, some w299, some w2611, some w70, some w110, some w13, none, none,
  none, some w2, none, some w298, none, some w69, none, some w12, none, none, none, some w25,
  none, some w1075, none, some w255, none, none, none, none, none, none, some w77, none,
  some w633, none, none, some w419, none, none, none, none, none, some w66, none, none,
  none, some w1151, none, none, none, none, none, none, some w74, none, some w812, some w15709,
  none, none, none, none, none, none, none, some w81, none, some w3093, none, none,
  none, none, none, none, none, none, some w94, some w4654, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w1156, some w6906, some w7346, some w1323,
  some w80, some w449, none, none, some w183, some w121, some w1174, some w6905, some w7345, some w1333, some w85, some w204,
  none, none, none, some w158, some w111, some w12873, some w1432, some w2542, none, none, none, none,
  none, none, some w264, some w1571, some w2256, none, none, some w1036, none, none, none, none,
  none, some w308, some w169, none, none, some w1110, none, none, none, none, none, none,
  some w336, some w174, some w3287, some w11545, none, none, none, none, none, none, none, some w385,
  some w167, some w6507, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1895, none, none, some w5219, some w1538, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1670, some w17738, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4124
]
private def group15_pathWords56 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390167585, 444617827105, 508292250145, 581519909665, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 444617827090, 0, 581519909650,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 444617826835, 0,
  581519909395, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  508292636980, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 696108287845, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 696113191030, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108287335, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696113190520, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 23211885345, 27788612385, 31768265505, 36344992545,
  40926266145, 45507564593, 0, 0, 14049315234, 18630611730, 23211885330, 27788612370, 31768265490,
  36344992530, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27788614179,
  31764095507, 36344994339, 0, 0, 0, 0, 0, 0, 23211909684,
  27256299828, 31768289844, 0, 0, 43546867284, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41376045174, 43506767958, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43507074407, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1736786721, 0,
  0, 2555656737, 2844082977, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2585867350, 2719192150, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719171977
]⟩

private def group15_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18042252706343, group15_pathWords56, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group15_pathWords56.checked 18042252706343 = true from checked_of_cells (cells := group15_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w3075, some w166, some w3, some w1228, none, some w132, some w70, none, some w2469, none, none,
  some w26, some w2, some w1227, none, some w131, some w69, some w228, some w579, none, none, none, some w25,
  some w5603, none, some w921, some w255, some w227, some w56, none, none, none, none, some w27, none,
  none, none, none, some w419, none, none, none, none, none, some w31, none, none,
  some w650, some w3576, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w5366, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w130, some w116, some w6897, some w2147, some w1108, some w1323,
  none, some w2765, none, none, some w613, some w121, some w6896, some w2146, some w1157, some w1333, some w124, some w88,
  none, none, none, some w158, some w111, some w7870, some w1432, some w2542, some w123, some w93, none, none,
  none, none, some w656, some w82, none, none, none, some w1036, none, none, none, none,
  none, some w773, some w86, none, some w6936, some w1542, none, none, none, none, none, none,
  some w832, some w90, some w1873, some w7410, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4539, some w24300, none, some w2664, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w8418, none, some w936, none, none, none, none, none, none,
  none, none, none, some w2529
]
private def group15_pathWords57 : PathTable 10 := ⟨#[
  0, 181353801025, 217592587585, 298089816865, 371385279265, 0, 508224447265, 581519909665, 0,
  696749876545, 0, 0, 251665994770, 298089816850, 371385279250, 0, 508224447250, 581519909650,
  654820250530, 702637560850, 0, 0, 0, 298089816595, 371385278995, 0, 508224446995,
  581519909395, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 726689679205, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 696113448295, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 15729124673, 18630611745, 23211578145, 27787895585, 31764026145, 36344992545,
  0, 43914847553, 0, 0, 15442793490, 18630611730, 23211578130, 27787895570, 31764026130,
  36344992530, 40926265650, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27787895315,
  31764095507, 36344994339, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 0, 0, 43546867284, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 39494911845, 43789879141, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 41391573110, 43507090518, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985254177,
  2271562033, 0, 2844222785, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2301707623, 0, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2719241848
]⟩

private def group15_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18042235929103, group15_pathWords57, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group15_pathWords57.checked 18042235929103 = true from checked_of_cells (cells := group15_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1228, none, some w132, some w70, none, some w117, none, none,
  none, some w2, some w1227, none, some w131, some w69, none, some w1103, none, none, none, none,
  some w5881, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w461, none, none, none, none, none, some w4, none, none,
  some w196, some w1425, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w3445, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w6897, some w2147, some w1108, some w1323,
  some w79, some w41, none, none, some w1268, some w121, some w6896, some w2146, some w1157, some w1333, none, some w456,
  none, none, none, some w678, some w280, some w8493, some w5540, some w5553, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, none, some w1746, none, none, none, none,
  none, some w191, some w21, none, some w3065, some w734, none, none, none, none, none, none,
  some w222, some w23, some w882, some w5581, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w9995, some w14633, none, some w1760, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7267, none, some w351, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group15_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371385279265, 0, 508224447265, 581519909665, 0,
  702637560865, 0, 0, 0, 298089816850, 371385279250, 0, 508224447250, 581519909650,
  0, 700507972930, 0, 0, 0, 0, 371384785315, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 726673950565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700643296615, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211578145, 27787895585, 31764026145, 36344992545,
  40926265905, 45507564577, 0, 0, 13313205570, 18630611730, 23211578130, 27787895570, 31764026130,
  36344992530, 0, 43914847554, 0, 0, 0, 18630611235, 23211885075, 27787401635,
  31764025635, 36344992035, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 43781748308, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 39479183205, 43774150501, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390590070, 43790206038, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1985254162, 2271562002, 0, 2844222786, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2299676007, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group15_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905065411095, group15_pathWords58, 3, [1, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group15_pathWords58.checked 17905065411095 = true from checked_of_cells (cells := group15_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w11629, some w5879, some w30237, some w8004, some w30522, none, some w19638, none, some w2624, none, none,
  none, none, none, none, none, none, none, some w2623, none, none, none, some w25,
  some w744, none, none, some w10422, none, none, none, none, none, none, some w19377, some w490,
  some w5071, some w426, none, some w32359, none, none, none, none, none, none, none, some w5343,
  none, none, none, none, none, none, none, none, some w4852, some w31326, none, some w32358,
  none, none, none, none, none, none, none, some w5342, none, none, none, none,
  none, none, none, none, none, none, some w5351, some w32356, none, none, none, none,
  none, none, none, none, none, some w5364, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w26234, none, some w26648, none, some w18685,
  none, some w141, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w12878, none, some w1522, none, some w11547, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w7922, none, some w29077, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w8593,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3507,
  none, some w4749, none, some w24294, none, some w3266, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w23867, none, some w6856, none, some w9155,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w24434, none, some w25739, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24987
]
private def group15_pathWords59 : PathTable 10 := ⟨#[
  0, 182946514225, 228815575585, 302048123425, 362514326065, 430897142305, 0, 581504180785, 0,
  728120972065, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728120972050, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  581504180755, 0, 0, 0, 0, 0, 0, 356795385700, 444690731860,
  517981943140, 591129704020, 0, 696111371620, 0, 0, 0, 0, 0,
  0, 0, 591129704005, 0, 0, 0, 0, 0, 0,
  0, 0, 517981943110, 580645459270, 0, 696111371590, 0, 0, 0,
  0, 0, 0, 0, 591129695335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982103160, 696111220120, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696109000585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18916922145, 0, 26937422625, 0, 36864160545,
  0, 45507564321, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793171284, 0, 36945753684, 0, 43506960724, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36945605958, 0, 43544778054, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43506812536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1167618849, 0, 1737052961, 0,
  2271499041, 0, 2841015073, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1731373396, 0, 2309100372, 0, 2719184468, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309109062, 0, 2844210502, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2721400440
]⟩

private def group15_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17768415126279, group15_pathWords59, 2, [0, 3, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group15_pathWords59.checked 17768415126279 = true from checked_of_cells (cells := group15_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w137, some w1631, some w31100, some w8047, some w110, some w13, none, none,
  none, some w2, some w136, none, none, some w8046, none, some w12, none, none, none, some w25,
  some w744, none, none, some w10422, none, none, none, none, none, none, some w77, none,
  none, some w1092, none, none, none, none, none, none, none, some w66, some w1405, some w19637,
  none, some w19843, none, none, none, none, none, none, some w74, none, none, some w1304,
  none, none, none, none, none, none, none, some w81, none, some w19842, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w340, some w18233, none, none, some w350,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w264, none, none, some w2600, none, none, none, none, none, none,
  none, none, none, some w4161, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w23577,
  some w1786, none, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724, none, none, some w14636, none, none,
  none, none, none, none, none, none, none, some w2111
]
private def group15_pathWords60 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 362514326305, 444685629985, 517902449185, 581504181025, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 581504181010,
  0, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  581504180755, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 581525184820, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 581501528725, 0, 696108087445, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 696108030070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108079495, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18916942625, 24032723745, 0, 0, 36345324321,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  0, 0, 36345324084, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 36945605733, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1180279585, 1450744353, 0, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372, 0, 0, 2271582772, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309100357
]⟩

private def group15_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18043292901927, group15_pathWords60, 2, [0, 3, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group15_pathWords60.checked 18043292901927 = true from checked_of_cells (cells := group15_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w797, none, some w721, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  none, some w1092, none, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, some w758,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w18084, some w14, some w1025, some w4789, some w350,
  some w80, some w141, none, none, some w183, some w51, some w15, some w1043, none, some w360, some w85, some w142,
  none, none, none, some w158, some w111, none, none, some w1217, none, none, none, none,
  none, none, some w264, some w12860, some w1791, some w13018, some w343, some w8622, none, none, none, none,
  none, some w752, some w169, some w284, none, some w1100, none, none, none, none, none, none,
  some w862, some w174, some w1175, some w1195, none, none, none, none, none, none, none, some w1053,
  some w167, some w2450, none, none, none, none, none, none, none, none, some w1129, some w8621,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w23505,
  none, none, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17557
]
private def group15_pathWords61 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434926880545, 0, 591149754145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  0, 581525184820, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18162738977, 23211909921, 27792851745, 32368769569, 36345324321,
  40926266145, 45507564321, 0, 0, 14049315234, 18630613554, 23211909906, 27792851730, 0,
  36345324306, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 36345324051, 0, 0, 0, 0, 0, 0, 23211909684,
  27271831860, 31769370932, 36866302260, 41390601812, 45456236852, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 36946650981, 0, 45507285829, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 40921805910, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 43506751879, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 45453873784,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1129940769, 0, 0, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2304143924
]⟩

private def group15_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18043292959527, group15_pathWords61, 3, [0, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group15_pathWords61.checked 18043292959527 = true from checked_of_cells (cells := group15_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w797, none, some w721, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w1162,
  none, some w1092, none, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1245, none, some w758,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w1899, some w274, some w14, some w1025, some w4789, some w350,
  some w80, some w973, none, none, some w183, some w273, some w15, some w1043, none, some w360, some w85, some w993,
  none, none, none, some w1052, some w111, some w1121, none, some w1217, none, none, none, none,
  none, none, some w1599, some w12860, some w1791, some w13018, some w343, some w8622, none, none, none, none,
  none, some w308, some w169, some w284, none, some w1100, none, none, none, none, none, none,
  some w336, some w174, some w1175, some w1875, none, none, none, none, none, none, none, some w1521,
  some w167, some w2450, none, none, none, none, none, none, none, none, some w1622, some w8621,
  none, none, none, none, none, none, none, none, none, some w1822, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w17246,
  none, some w5770, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4311, none, some w24408, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5776
]
private def group15_pathWords62 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434926880545, 0, 591149754145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 581525184820, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 14050433569, 18648507169, 23211909921, 27792851745, 32368769569, 36345324321,
  40926266145, 45507494689, 0, 0, 14049315234, 18648507154, 23211909906, 27792851730, 0,
  36345324306, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  0, 36345324051, 0, 0, 0, 0, 0, 0, 23498203444,
  27271831860, 31769370932, 36866302260, 41390601812, 45456236852, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36946650981, 0, 45507285829, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40921805910, 45507294294, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 43506751879, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 45453873784,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1135171361, 0, 1733927713, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704599860, 0, 2304188724, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2267100246
]⟩

private def group15_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18043293483559, group15_pathWords62, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 43
  validPaths := (show group15_pathWords62.checked 18043293483559 = true from checked_of_cells (cells := group15_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group15_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w30071, some w30130, some w3, some w137, none, none, some w8047, none, none, none, none,
  some w30170, some w2, some w136, none, some w30890, some w8046, some w31803, some w32852, none, none, none, some w25,
  some w744, none, some w30889, some w10422, some w31802, some w32851, none, none, none, none, some w30482, some w15561,
  some w31004, none, some w598, none, none, none, none, none, none, none, none, none,
  some w5910, none, none, none, none, none, none, none, some w31003, none, none, none,
  none, none, none, none, none, none, none, some w31225, none, some w32525, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w32523, none, none, none, none, none, none,
  none, none, none, none, none, some w25898, some w26083, some w340, some w14, none, some w12904, some w350,
  none, none, none, none, some w7306, some w359, some w15, some w26647, some w12903, some w360, some w28375, some w29832,
  none, none, none, some w1463, some w111, some w26646, some w15074, some w1217, some w28374, some w29833, none, none,
  none, none, some w26572, some w26837, some w27284, some w27518, some w2449, some w1009, none, none, none, none,
  none, some w26839, none, none, some w8580, some w6173, none, none, none, none, none, none,
  some w27282, some w27517, none, some w29218, none, none, none, none, none, none, none, some w27513,
  none, some w29033, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w29032, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w23576, none, none, some w11103, none,
  none, none, none, none, none, none, none, none, some w24080
]
private def group15_pathWords63 : PathTable 10 := ⟨#[
  0, 153164736385, 217589245825, 298089816865, 362514326305, 0, 0, 581504181025, 0,
  0, 0, 0, 251612526610, 298089816850, 362514326290, 0, 507973735330, 581504181010,
  641132401570, 727265542450, 0, 0, 0, 298089816595, 362514326035, 0, 507973735075,
  581504180755, 641132401315, 727265542435, 0, 0, 0, 0, 384988972900, 444549212500,
  515717633380, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 662265427525, 0, 0, 0, 0, 0,
  0, 0, 515717633350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 554900739175, 0, 700642317415, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700642190425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11430815617, 15725782913, 18916942625, 23211909921, 0, 31748367137, 36345324321,
  0, 0, 0, 0, 15725918226, 18916942610, 23211909906, 26937398178, 31748367122,
  36345324306, 40070775090, 45454096402, 0, 0, 0, 18916942355, 23211909651, 26937397923,
  31748366867, 36345324051, 40070775075, 45454096403, 0, 0, 0, 0, 24060725092,
  27784292692, 32232352084, 34681296228, 41374217812, 43790136916, 0, 0, 0, 0,
  0, 27784325781, 0, 0, 41374217797, 43790136901, 0, 0, 0,
  0, 0, 0, 32231822662, 34681296198, 0, 43790144838, 0, 0,
  0, 0, 0, 0, 0, 34672825447, 0, 43512321127, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43512194137, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1180279315, 0,
  0, 1985585683, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2014488916
]⟩

private def group15_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18043294999047, group15_pathWords63, 3, [2, 3, 6]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group15_pathWords63.checked 18043294999047 = true from checked_of_cells (cells := group15_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch95 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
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
  none, some w11628, some w19344, some w3, some w137, none, none, some w8047, none, none, none, none,
  some w7438, some w2, some w136, none, none, some w8046, some w19765, some w8095, none, none, none, some w25,
  some w744, none, none, some w10422, some w19764, some w10483, none, none, none, none, some w19376, some w344,
  some w5072, none, none, some w461, none, none, none, none, none, none, none, none,
  none, some w5632, none, none, none, none, none, none, some w4200, none, none, none,
  none, none, none, none, none, none, none, some w4648, none, none, none, none,
  none, none, none, none, none, none, some w4653, some w32527, none, none, none, none,
  none, none, none, none, none, some w4657, none, none, none, none, none, none,
  none, none, none, none, none, some w18026, some w14895, some w340, some w14, none, some w12904, some w350,
  none, none, none, none, some w436, some w359, some w15, some w26893, some w12903, some w360, some w15303, some w8644,
  none, none, none, some w1463, some w111, some w26892, some w15074, some w1217, some w15302, some w13264, none, none,
  none, none, some w18167, some w18354, some w895, some w11445, none, some w1588, none, none, none, none,
  none, some w400, none, none, none, some w8595, none, none, none, none, none, none,
  some w18494, some w9314, none, some w5860, none, none, none, none, none, none, none, some w18709,
  some w8583, some w29221, none, none, none, none, none, none, none, none, some w18929, some w9380,
  none, none, none, none, none, none, none, none, none, some w19044, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w24295,
  none, some w2166, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24959
]
private def group16_pathWords0 : PathTable 10 := ⟨#[
  0, 153168077905, 217592587345, 298089816865, 362514326305, 0, 0, 581504181025, 0,
  0, 0, 0, 251665990930, 298089816850, 362514326290, 0, 0, 581504181010,
  654819267490, 728120971570, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  581504180755, 654819267235, 728120971555, 0, 0, 0, 0, 348742322020, 444690800980,
  517983049060, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 700643309125, 0, 0, 0, 0,
  0, 0, 517983049030, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147390055, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265218680, 700643100280, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700638848905,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157137, 15729124433, 18916942625, 23211909921, 0, 31748367137, 36345324321,
  0, 0, 0, 0, 15729124626, 18916942610, 23211909906, 27792839586, 31748367122,
  36345324306, 40926204210, 45507560722, 0, 0, 0, 18916942355, 23211909651, 27792839331,
  31748366867, 36345324051, 40926204195, 45507560723, 0, 0, 0, 0, 21787936612,
  27793170772, 32373940564, 36946711908, 0, 43513312852, 0, 0, 0, 0,
  0, 27793175061, 0, 0, 0, 43513312837, 0, 0, 0,
  0, 0, 0, 32373871942, 36946711878, 0, 43789949046, 0, 0,
  0, 0, 0, 0, 0, 36945613927, 41391576167, 43790193767, 0,
  0, 0, 0, 0, 0, 0, 0, 41374008952, 43789928056,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43508852617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271500563, 0, 2844222739, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2719303288
]⟩

private def group16_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18043561337415, group16_pathWords0, 3, [2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group16_pathWords0.checked 18043561337415 = true from checked_of_cells (cells := group16_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, some w137, none, none, some w8047, none, none, none, none,
  some w26, some w2, some w136, some w3868, some w31099, some w8046, some w228, some w50, none, none, none, some w25,
  some w744, some w4022, some w31098, some w10422, some w227, some w56, none, none, none, none, some w27, none,
  none, some w689, none, none, none, none, none, none, none, some w31, some w833, some w31398,
  none, some w19865, none, none, none, none, none, none, some w34, none, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, some w19864, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1478, none, none, none, none, none, some w124, some w88,
  none, none, none, none, none, none, none, none, some w123, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w23458, none, none, none,
  none, none, some w398, some w2964, none, none, none, none, none, none, none, none,
  some w611, some w6087, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25092
]
private def group16_pathWords1 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 362514326305, 0, 0, 581504181025, 0,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 444685620130, 517902439330, 581504181010,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 362514326035, 444685619875, 517902439075,
  581504180755, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 581525189140, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 581499562645, 0, 700637935765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637927815, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15729124370, 0, 0, 0, 0,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 982869010, 0, 0, 0,
  0, 0, 2557891602, 2844222482, 0, 0, 0, 0, 0,
  0, 0, 0, 2557891603, 2844222483, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866905
]⟩

private def group16_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18043292901903, group16_pathWords1, 2, [1, 2, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group16_pathWords1.checked 18043292901903 = true from checked_of_cells (cells := group16_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w1631, none, some w807, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  none, some w1092, none, some w419, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, some w1304,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w116, some w14, some w1025, some w4789, some w350,
  some w80, some w141, none, none, some w183, some w121, some w15, some w1043, none, some w360, some w85, some w142,
  none, none, none, some w158, some w111, none, none, some w1217, none, none, none, none,
  none, none, some w264, some w168, some w1791, some w2600, some w1226, some w1036, none, none, none, none,
  none, some w752, some w169, some w1218, none, some w1110, none, none, none, none, none, none,
  some w862, some w174, none, some w9367, none, none, none, none, none, none, none, some w1053,
  some w167, some w2450, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3507,
  none, some w4749, none, none, none, some w3266, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4311, none, none, none, some w3139,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w8462
]
private def group16_pathWords2 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444685629985, 0, 581519514145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  0, 581525184820, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 696108030070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630611745, 23211909921, 27792851745, 32368769569, 36345324321,
  40926266145, 45507564321, 0, 0, 14049315234, 18630611730, 23211909906, 27792851730, 0,
  36345324306, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 36345324051, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 31769370932, 36345324084, 41373890132, 43546867284, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 36945606501, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 0, 43506960726, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 43506751879, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1167618849, 0, 1737052961, 0,
  0, 0, 2841015073, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704599860, 0, 0, 0, 2844222772, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844210262
]⟩

private def group16_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18044366766887, group16_pathWords2, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group16_pathWords2.checked 18044366766887 = true from checked_of_cells (cells := group16_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, none, some w1392, none, some w13, none, none,
  none, some w2, none, none, none, some w1559, none, some w12, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, some w461, none, none, none, none, none, some w4, none, none,
  none, some w3446, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1025, some w3398, some w350,
  some w80, some w41, none, none, some w1898, some w121, some w15, some w1043, some w4151, some w360, some w85, some w204,
  none, none, none, some w678, some w9219, some w368, some w2333, some w27784, some w16, some w92, none, none,
  none, none, some w156, some w22, some w622, some w2336, none, some w1746, none, none, none, none,
  none, some w191, some w21, none, none, some w1203, none, none, none, none, none, none,
  some w222, some w23, none, some w9385, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2799, none, none,
  none, some w1021, none, some w1760, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w10015, none, some w1943,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group16_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 0, 581525189665, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 581519517970,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 700643309140, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 701188638565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792851745, 31769375777, 36345324321,
  40926266145, 45507564577, 0, 0, 14049315090, 18630611730, 23211909906, 27792851730, 31763704082,
  36345324306, 40926266130, 45507564594, 0, 0, 0, 18630611235, 23211872835, 27792851475,
  31763601827, 36345287235, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 31769375012, 36345295140, 0, 43781748308, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 43824289910, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164413202, 0, 0,
  0, 2271560466, 0, 2844222786, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271580452, 0, 2744677972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group16_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17907196117559, group16_pathWords3, 3, [1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group16_pathWords3.checked 17907196117559 = true from checked_of_cells (cells := group16_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w24, some w1, some w3, some w78, some w1631, none, some w70, some w110, some w13, none, none,
  none, some w2, none, none, none, some w69, none, some w12, none, none, none, some w25,
  none, none, none, some w255, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, some w419, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1156, some w1025, some w320, some w7911,
  some w80, some w41, none, none, some w17, some w121, some w1174, some w1043, some w328, some w8537, some w85, some w204,
  none, none, none, some w158, some w280, some w368, some w1432, some w3403, some w16, some w92, none, none,
  none, none, some w156, some w22, some w622, some w2336, none, some w1036, none, none, none, none,
  none, some w191, some w21, none, none, some w1110, none, none, none, none, none, none,
  some w222, some w23, none, some w918, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2063, none, none, none, some w1223,
  none, some w5795, none, none, none, none, none, none, none, some w8413, none, some w1943,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group16_pathWords4 : PathTable 10 := ⟨#[
  0, 182946518065, 251665994785, 298089816865, 371390559265, 444685629985, 0, 581519909665, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  581519909395, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 696113460820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211885345, 27792851745, 31764095777, 36345299745,
  40926266145, 45507564577, 0, 0, 15729124674, 18630611730, 23211885330, 27792851730, 31764095762,
  36345299730, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211885075, 27792851475,
  31764095507, 36345299475, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 31769375012, 36345295140, 0, 43546867284, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413347, 0,
  0, 0, 2271560211, 0, 2844222787, 0, 0, 0, 0,
  0, 0, 0, 2271580964, 0, 2744677972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group16_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18046514119223, group16_pathWords4, 3, [2, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group16_pathWords4.checked 18046514119223 = true from checked_of_cells (cells := group16_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w70, none, some w117, none, none,
  none, some w2, none, none, none, some w69, none, some w1103, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, some w461, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1233, some w320, some w1323,
  some w79, some w41, none, none, some w1268, some w121, some w15, none, some w328, some w1333, none, some w456,
  none, none, none, some w678, some w280, some w368, some w2333, some w3403, some w16, some w92, none, none,
  none, none, some w156, some w22, some w622, some w2336, none, some w1746, none, none, none, none,
  none, some w191, some w21, none, none, some w1203, none, none, none, none, none, none,
  some w222, some w23, none, some w918, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2799, none, none,
  none, some w8412, none, some w1760, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w10015, none, some w1943,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group16_pathWords5 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 581519909665, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 700507972930, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 700643309140, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792851505, 31764095777, 36344992545,
  40926265905, 45507564577, 0, 0, 13313205570, 18630611730, 23211909906, 0, 31764095762,
  36344992530, 0, 43914847554, 0, 0, 0, 18630611235, 23211885075, 27792851475,
  31763601827, 36345299475, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 31769375012, 36345295140, 0, 43781748308, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164413202, 0, 0,
  0, 2271580946, 0, 2844222786, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271580452, 0, 2744677972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group16_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17909343601175, group16_pathWords5, 3, [1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group16_pathWords5.checked 17909343601175 = true from checked_of_cells (cells := group16_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w8035, some w990, some w614, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w490,
  none, some w3193, none, some w67, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w209, some w14, none, some w4343, some w1375,
  some w2504, some w141, none, none, some w17, some w51, some w15, some w373, none, some w2756, none, some w142,
  none, none, none, some w158, some w111, some w2597, some w297, some w18631, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1792, some w503, some w162, some w365, none, none, none, none,
  none, some w752, some w532, some w4792, none, none, none, none, none, none, none, none,
  some w862, some w23, none, none, none, none, none, none, none, none, none, some w1053,
  some w35, some w6506, none, none, none, none, none, none, none, none, some w1129, some w37,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4531, some w955,
  none, none, none, none, none, some w4129, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4534, none, none, none, none,
  none, some w4321, none, none, none, none, none, none, none, none, none, some w2590
]
private def group16_pathWords6 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 517918173745, 581592896545, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690731860,
  0, 581592814420, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630613537, 23211909921, 0, 31837082657, 36344965681,
  40926263841, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 0,
  36349556034, 0, 45507564306, 0, 0, 0, 18630613539, 23211909651, 27793171539,
  32369885715, 36349551699, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32369881380, 36349554980, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793170741, 31837065797, 36349550901, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41390589287, 43506821511, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 982930465, 1164550945, 0, 0, 0,
  0, 0, 2841985585, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164550675, 0,
  0, 0, 0, 0, 2841985555, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2841981220
]⟩

private def group16_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18047587861271, group16_pathWords6, 3, [0, 2, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group16_pathWords6.checked 18047587861271 = true from checked_of_cells (cells := group16_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w989, some w603, some w13372, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w109,
  none, some w1039, none, some w1113, none, none, none, none, none, some w66, none, some w416,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w209, some w14, none, some w902, some w526,
  some w80, some w1037, none, none, some w183, some w51, some w15, some w1763, some w917, some w15188, some w85, some w204,
  none, none, none, some w158, some w111, some w3273, none, some w18632, none, some w176, none, none,
  none, none, some w264, some w168, some w15117, some w1520, some w1554, some w2175, none, none, none, none,
  none, some w146, some w1480, some w1819, none, none, none, none, none, none, none, none,
  some w159, some w174, none, none, none, none, none, none, none, none, none, some w200,
  some w167, some w3855, none, none, none, none, none, none, none, none, some w234, some w161,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, some w6832, none, some w955,
  none, none, none, none, none, some w1537, none, none, none, some w2109, none, none,
  none, none, none, some w4322, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w25610
]
private def group16_pathWords7 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690810145, 517918177825, 581592892705, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690797140,
  0, 581592879700, 0, 728121024820, 0, 0, 0, 0, 0,
  444690731845, 0, 581592814405, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613537, 23211909921, 0, 32369885985, 36344969761,
  40926266145, 45507564081, 0, 0, 14049315234, 18630613554, 23211909906, 27793175634, 32369885970,
  36349555794, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27793171779,
  0, 36349551939, 0, 45507564051, 0, 0, 0, 0, 23211909684,
  27793170740, 32369877300, 36349550900, 40926257460, 45507564084, 0, 0, 0, 0,
  0, 27793174821, 31837000517, 36349554981, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41373877607, 43774208391, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714495025, 0, 1164550945, 0, 0, 0,
  0, 0, 2841985825, 0, 0, 0, 1164550930, 0, 0,
  0, 0, 0, 2841985810, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2841977140
]⟩

private def group16_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18047587861159, group16_pathWords7, 3, [0, 1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group16_pathWords7.checked 18047587861159 = true from checked_of_cells (cells := group16_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w823, none, some w431, none, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  some w72, some w3193, none, some w4041, none, none, none, none, none, some w66, none, some w416,
  none, some w154, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w1501, some w14, none, some w902, some w1286,
  some w80, some w141, none, none, some w183, some w51, some w15, none, some w917, none, some w85, some w142,
  none, none, none, some w158, some w111, none, some w2290, none, none, none, none, none,
  none, none, some w264, some w168, some w7893, some w1520, some w5566, some w1196, none, none, none, none,
  none, some w752, some w12942, some w4792, some w1182, some w919, none, none, none, none, none, none,
  some w862, some w174, none, none, none, none, none, none, none, none, none, some w1053,
  some w167, some w6506, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, some w4313, none, none, some w1537, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w12552, none, none, some w2875,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2588
]
private def group16_pathWords8 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361760323105, 0, 517983196705, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  517982987860, 581592814420, 0, 728120824660, 0, 0, 0, 0, 0,
  444690731845, 0, 581592814405, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18162939425, 23211909921, 0, 32369885985, 36946859553,
  40926266145, 45507564321, 0, 0, 14049315234, 18630613554, 23211909906, 0, 32369885970,
  0, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 0,
  32373892419, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373892404, 36349550900, 40926057300, 45507551540, 0, 0, 0, 0,
  0, 27793170741, 32369677125, 36349550901, 40926057285, 45507551541, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 43506821511, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 2023117601,
  0, 0, 2841985825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023104820, 0, 0, 2844222004, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2719171943
]⟩

private def group16_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18047587863335, group16_pathWords8, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group16_pathWords8.checked 18047587863335 = true from checked_of_cells (cells := group16_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w797, some w603, some w721, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  none, some w97, none, some w2007, none, none, none, none, none, some w66, none, some w416,
  none, none, none, none, none, none, none, none, some w74, none, none, some w758,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, some w11775, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w12762, some w12764, some w209, some w14, none, some w902, some w526,
  some w80, some w449, none, none, some w183, some w51, some w15, some w1550, some w917, some w1199, some w85, some w204,
  none, none, none, some w2743, some w111, none, none, some w2150, none, some w19061, none, none,
  none, none, some w18214, some w168, some w4580, some w1520, some w343, some w4619, none, none, none, none,
  none, some w18379, some w1480, some w18698, none, some w13236, none, none, none, none, none, none,
  some w336, some w174, some w1175, some w1875, none, none, none, none, none, none, none, some w13020,
  some w167, some w13232, none, none, none, none, none, none, none, none, some w13079, some w13233,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, none, none, none, some w1537, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w17914
]
private def group16_pathWords9 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434926880545, 517918177825, 591149754145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591146415700, 0, 700389561940, 0, 0, 0, 0, 0,
  444690731845, 0, 581592814405, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 727548367480, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10613052465, 14049445665, 18630613537, 23211909921, 0, 32369885985, 36344969761,
  40926266145, 45507564593, 0, 0, 14049315234, 18630613554, 23211909906, 27182930034, 32369885970,
  36946859634, 40926266130, 45507564594, 0, 0, 0, 18632700435, 23211909651, 0,
  0, 36946011459, 0, 43612988739, 0, 0, 0, 0, 23245300020,
  27793170740, 30622258772, 36349550900, 41390601812, 43796436564, 0, 0, 0, 0,
  0, 28327416645, 31837000517, 36883796805, 0, 45473731397, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40921805910, 45507294294, 0, 0,
  0, 0, 0, 0, 0, 36881838375, 41373877607, 45471772967, 0,
  0, 0, 0, 0, 0, 0, 0, 40353600120, 45471773304,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 0,
  0, 0, 2841985825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2842108212
]⟩

private def group16_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18047587926567, group16_pathWords9, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group16_pathWords9.checked 18047587926567 = true from checked_of_cells (cells := group16_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, some w84, none, some w666, none, none, none, none,
  some w26, some w2, some w19429, some w83, some w3191, some w665, some w228, some w50, none, none, none, some w25,
  some w19428, some w322, some w3190, some w1732, some w227, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w846,
  none, some w9497, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w3526, some w2251, some w3157, some w18592,
  none, none, none, none, none, some w51, some w3525, some w692, some w3156, some w6927, some w124, some w88,
  none, none, none, some w158, some w9217, some w1789, some w9248, some w11403, some w123, some w93, none, none,
  none, none, some w563, some w82, none, some w1272, none, none, none, none, none, none,
  none, some w675, some w1402, some w5555, some w1948, some w19041, none, none, none, none, none, none,
  some w725, some w90, none, some w15391, none, none, none, none, none, none, none, some w781,
  some w113, some w6164, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w17327, none, none, some w6853,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1686
]
private def group16_pathWords10 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 434991899425, 0, 580985135905, 0,
  0, 0, 0, 251665994770, 298089816850, 371924931490, 434991899410, 517918167970, 580985135890,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 371924931235, 434991899155, 517918167715,
  580985135635, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 700638005605, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 22672941857, 27186993697, 31229322017, 36311570977,
  0, 0, 0, 0, 0, 18630613554, 22672941842, 27186993714, 31229322002,
  36311570994, 40926265650, 45507564562, 0, 0, 0, 18630613539, 22672941587, 27186993699,
  31229321747, 36311570979, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 36349555220, 0, 0, 0, 0, 0, 0,
  0, 27793170757, 31837069637, 36349550917, 41391572837, 43508009317, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 43789875350, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43507870087, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1452831763,
  0, 0, 2271846931, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309169477
]⟩

private def group16_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18047588123151, group16_pathWords10, 3, [2, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group16_pathWords10.checked 18047588123151 = true from checked_of_cells (cells := group16_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w11635, some w4188, some w994, some w8033, some w6558, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w2771, some w426, some w215, some w4863, none, none, none, none, none, some w66, none, some w416,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2208, some w14956, some w1761, some w902, some w10200,
  some w80, some w449, none, none, some w183, some w2246, some w9215, some w1725, some w917, some w9283, some w85, some w204,
  none, none, none, some w158, some w111, none, none, none, none, none, none, none,
  none, none, some w264, some w168, some w7880, some w1520, some w1226, some w1130, none, none, none, none,
  none, some w308, some w1480, some w2755, some w1160, some w6953, none, none, none, none, none, none,
  some w336, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, some w2763, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, some w14603, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3512, some w7266, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24203
]
private def group16_pathWords11 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298084506145, 361724549665, 434923674145, 516274166305, 580698675745, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  516220950100, 591129704020, 661982312020, 696111371860, 0, 0, 0, 0, 0,
  444690731845, 0, 581592814405, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18632700705, 22606682657, 27182799393, 32369885985, 35237829153,
  40926266145, 45507564593, 0, 0, 14049315234, 18632700690, 22607784354, 27182729634, 32369885970,
  36293667234, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 30889645652, 36349550900, 41373890132, 43507021396, 0, 0, 0, 0,
  0, 27793171269, 31837000517, 36349551429, 41373894501, 43506960741, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43541424519, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 2023117873,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1989812532, 2271846964, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2199038311
]⟩

private def group16_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17772718473767, group16_pathWords11, 3, [0, 3, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group16_pathWords11.checked 17772718473767 = true from checked_of_cells (cells := group16_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w4395, none, some w627, none, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  some w1607, some w3193, some w62, some w32869, none, none, none, none, none, some w66, none, some w416,
  none, some w1190, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w325, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w18085, some w14, some w2668, some w902, some w526,
  some w80, some w141, none, none, some w183, some w51, some w15, none, some w917, none, some w85, some w142,
  none, none, none, some w158, some w111, none, some w18464, none, some w3068, none, none, none,
  none, none, some w264, some w168, some w27301, some w1520, some w10288, some w19271, none, none, none, none,
  none, some w752, some w18456, some w4792, some w15276, some w9399, none, none, none, none, none, none,
  some w862, some w174, none, some w1356, none, none, none, none, none, none, none, some w1053,
  some w2213, some w1389, none, none, none, none, none, none, none, none, some w1129, some w15467,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, none, none, some w772, some w1537, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17629, some w17916,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w10055
]
private def group16_pathWords12 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361760192545, 0, 508219267105, 0, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  515953563220, 581592814420, 662249698900, 727586050900, 0, 0, 0, 0, 0,
  444690731845, 0, 581592814405, 0, 727586050885, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18162808865, 23211909921, 27182929953, 32369885985, 36344969761,
  40926266145, 45507564321, 0, 0, 14049315234, 18630613554, 23211909906, 0, 32369885970,
  0, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 0,
  32256910659, 0, 41381487939, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32256910644, 36349550900, 41381487924, 45474128180, 0, 0, 0, 0,
  0, 27793170741, 31834903365, 36349550901, 40391283525, 45474128181, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 0, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 40837006695, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 45471772968,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 0,
  0, 2557891361, 2841985825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2524455220, 2842133044, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719171945
]⟩

private def group16_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18047592055591, group16_pathWords12, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group16_pathWords12.checked 18047592055591 = true from checked_of_cells (cells := group16_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w3422, none, some w3306, none, some w110, some w13, none, none,
  none, some w2, some w3421, none, some w3305, none, none, some w12, none, none, none, some w25,
  some w11644, none, some w11693, none, none, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, some w19568, some w416,
  some w1910, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w18020, some w18036, some w4987, some w14, some w245, some w902, some w4157,
  some w80, some w15471, none, none, some w183, some w4986, some w15, some w258, some w917, some w4352, some w85, some w15470,
  none, none, none, some w11284, some w111, some w1373, some w18473, some w12973, none, none, none, none,
  none, none, some w264, some w168, none, some w1520, none, none, none, none, none, none,
  none, some w308, some w1480, some w2755, some w4004, some w2451, none, none, none, none, none, none,
  some w336, some w174, some w3678, none, none, none, none, none, none, none, none, some w385,
  some w167, some w19029, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w19028, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2325, none, none, none, some w24611, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w8438
]
private def group16_pathWords13 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 363049100065, 0, 516560626465, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 363049100050, 0, 516560626450, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 363049099795, 0, 516560626195,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 516521372005, 581592814405, 661982054245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11432068145, 14100634145, 19451716385, 23211909921, 27188110113, 32369885985, 35524289313,
  40926266145, 45474136865, 0, 0, 14049315234, 19451716370, 23211909906, 27188110098, 32369885970,
  35524289298, 40926266130, 45474136850, 0, 0, 0, 19451716115, 23211909651, 27188109843,
  32285039139, 35524289043, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36349550900, 0, 0, 0, 0, 0, 0,
  0, 27793171269, 31837000517, 36349551429, 41376057189, 43506763621, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373878390, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43506764135, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506763625, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450722081, 0, 0,
  0, 2524463905, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2587133797
]⟩

private def group16_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18047604638247, group16_pathWords13, 3, [0, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group16_pathWords13.checked 18047604638247 = true from checked_of_cells (cells := group16_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w823, none, some w431, some w807, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  some w72, some w3193, none, some w4041, none, none, none, none, none, some w66, none, some w416,
  none, some w154, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w116, some w14, none, some w902, some w1286,
  some w80, some w141, none, none, some w183, some w121, some w15, none, some w917, some w1573, some w85, some w142,
  none, none, none, some w158, some w111, none, some w2290, none, none, none, none, none,
  none, none, some w264, some w168, some w7893, some w1520, some w5566, some w1196, none, none, none, none,
  none, some w752, some w12942, some w4792, some w1182, some w919, none, none, none, none, none, none,
  some w862, some w174, none, none, none, none, none, none, none, none, none, some w1053,
  some w167, some w7412, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, some w4313, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w12552, some w7266, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230
]
private def group16_pathWords14 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361760323105, 0, 517983196705, 581519514145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  517982987860, 581592814420, 0, 728120824660, 0, 0, 0, 0, 0,
  444690731845, 0, 581592814405, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630611745, 23211909921, 0, 32369885985, 36946859553,
  40926266145, 45507564321, 0, 0, 14049315234, 18630611730, 23211909906, 0, 32369885970,
  36344969634, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 0,
  32373892419, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373892404, 36349550900, 40926057300, 45507551540, 0, 0, 0, 0,
  0, 27793170741, 32369677125, 36349550901, 40926057285, 45507551541, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 43592726919, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 2023117601,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023104820, 2271846964, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671
]⟩

private def group16_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18048661605159, group16_pathWords14, 3, [0, 3, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group16_pathWords14.checked 18048661605159 = true from checked_of_cells (cells := group16_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w19361, some w704, none, none, some w807, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  some w265, some w3193, none, some w419, none, none, none, none, none, some w66, none, some w416,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w116, some w26349, none, some w902, some w7909,
  some w80, some w141, none, none, some w183, some w121, some w4329, none, some w917, some w1573, some w85, some w142,
  none, none, none, some w158, some w111, none, none, none, none, none, none, none,
  none, none, some w264, some w168, some w7887, some w1520, none, some w1036, none, none, none, none,
  none, some w752, some w1480, some w4792, none, some w1110, none, none, none, none, none, none,
  some w862, some w174, none, none, none, none, none, none, none, none, none, some w1053,
  some w167, some w6506, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w12467,
  some w1106, none, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4965, none, none, some w7266, none, none,
  none, none, none, none, none, none, none, some w14640
]
private def group16_pathWords15 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 297266616865, 361691126305, 0, 0, 581519514145, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  517981943380, 581592814420, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 581592814405, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630611745, 22388709921, 0, 32369885985, 36344928801,
  40926266145, 45507564321, 0, 0, 14049315234, 18630611730, 22605695394, 0, 32369885970,
  36344969634, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 31837000532, 36349550900, 0, 43546867284, 0, 0, 0, 0,
  0, 27793170741, 31837000517, 36349550901, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 43506821511, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164155425, 1450742561, 0, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452941620, 0, 0, 2271846964, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2271846965
]⟩

private def group16_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17773783700263, group16_pathWords15, 3, [0, 3, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group16_pathWords15.checked 17773783700263 = true from checked_of_cells (cells := group16_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w15515, some w4188, none, some w8033, some w807, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  some w2771, some w3193, some w215, some w419, none, none, none, none, none, some w66, none, some w416,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w116, some w14976, some w1761, some w902, some w7909,
  some w80, some w141, none, none, some w183, some w121, some w9215, none, some w917, some w1573, some w85, some w142,
  none, none, none, some w158, some w111, none, none, none, none, none, none, none,
  none, none, some w264, some w168, some w7887, some w1520, some w1587, some w1130, none, none, none, none,
  none, some w752, some w1480, some w4792, some w1160, some w1110, none, none, none, none, none, none,
  some w862, some w174, none, none, none, none, none, none, none, none, none, some w1053,
  some w167, some w6506, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, some w4313, none, none, some w1537, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3512, none, none, some w3139,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2588
]
private def group16_pathWords16 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089421345, 361724549665, 0, 516274166305, 581519514145, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  516220950100, 581592814420, 661982312020, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 581592814405, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630611745, 23211514401, 27182799393, 32369885985, 36344928801,
  40926266145, 45507564321, 0, 0, 14049315234, 18630611730, 22607784354, 0, 32369885970,
  36344969634, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 31837000532, 36349550900, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 27793170741, 31837000517, 36349550901, 41373894501, 43507091301, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 43506821511, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 2023117601,
  0, 0, 2841985825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1989812532, 0, 0, 2844222772, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2719171943
]⟩

private def group16_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17773792084775, group16_pathWords16, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group16_pathWords16.checked 17773792084775 = true from checked_of_cells (cells := group16_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w24, some w3698, some w15515, some w4188, some w5609, some w8033, some w807, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w1436,
  none, none, none, none, none, none, none, none, none, none, some w1630, none,
  some w1634, none, some w215, some w419, none, none, none, none, none, some w66, none, some w416,
  none, none, none, none, none, none, none, none, some w74, none, some w812, none,
  none, none, none, none, none, none, none, some w81, none, some w3092, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w2468, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w11278, some w14976, some w1761, some w902, some w10200,
  some w80, some w449, none, none, some w11250, some w11277, some w9215, some w6458, some w917, some w1573, some w85, some w204,
  none, none, none, some w10120, some w7861, none, some w7888, none, none, none, none, none,
  none, none, some w12840, some w1571, some w12930, some w11400, some w1587, some w1130, none, none, none, none,
  none, some w308, some w1480, some w2755, some w1160, some w1110, none, none, none, none, none, none,
  some w336, some w174, some w3287, some w1793, none, none, none, none, none, none, none, some w385,
  some w167, some w6162, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w13163, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, some w14592, none, none, some w1537, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3512, none, none, some w6865,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2588
]
private def group16_pathWords17 : PathTable 10 := ⟨#[
  0, 182946518065, 224822467105, 298089421345, 361724549665, 444617431585, 516274166305, 581519514145, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298624590355, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 379946934580, 0,
  516849017140, 0, 661982312020, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 581592814405, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108026215, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108025705,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18664035105, 23211514401, 27182799393, 32369885985, 35237829153,
  40926266145, 45507564593, 0, 0, 14051404194, 18664035090, 22607784354, 27788589474, 32369885970,
  36344969634, 40926266130, 45507564594, 0, 0, 0, 18664036899, 23746683411, 0,
  32303063571, 0, 0, 0, 0, 0, 0, 0, 23746683444,
  27256299828, 32303063604, 35812679988, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 27793171269, 31837000517, 36349551429, 41373894501, 43507091301, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41376045174, 43506751606, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43507090791, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541432169, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 2018939681,
  0, 0, 2841985825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1989812532, 0, 0, 2721609300, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2719171943
]⟩

private def group16_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17773825638951, group16_pathWords17, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group16_pathWords17.checked 17773825638951 = true from checked_of_cells (cells := group16_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w4835, none, none, some w7461, some w807, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  some w15599, some w3193, none, some w419, none, none, none, none, none, some w66, some w6990, some w416,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1716, some w799, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1844, some w2116, some w116, some w1282, none, some w902, some w12976,
  some w80, some w1334, none, none, some w183, some w121, none, none, some w917, some w1573, some w85, some w1358,
  none, none, none, some w1431, some w111, none, none, none, none, none, none, none,
  none, none, some w1968, some w168, some w8512, some w1520, none, some w1036, none, none, none, none,
  none, some w752, some w15104, some w4792, none, some w1110, none, none, none, none, none, none,
  some w862, some w174, none, none, none, none, none, none, none, none, none, some w1053,
  some w167, some w2548, none, none, none, none, none, none, none, none, some w1904, some w161,
  none, none, none, none, none, none, none, none, none, some w1998, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4533,
  none, none, some w1499, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3512, some w14622, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w14662
]
private def group16_pathWords18 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 289213553185, 0, 0, 517095004705, 581519514145, 0,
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
  0, 0, 11434087473, 14049384993, 18630611745, 23211909681, 0, 32369885985, 36058667553,
  40926266145, 45506446113, 0, 0, 14049315234, 18630611730, 0, 0, 32369885970,
  36344969634, 40926266130, 45506446098, 0, 0, 0, 18631729683, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23229767988,
  27793170740, 32323019060, 36349550900, 0, 43546867284, 0, 0, 0, 0,
  0, 27793170741, 32323019061, 36349550901, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 43506751111, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877608, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751113, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164481313, 0, 0, 2019902241,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1989812532, 2258247988, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309109095
]⟩

private def group16_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17773850805031, group16_pathWords18, 3, [0, 3, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group16_pathWords18.checked 17773850805031 = true from checked_of_cells (cells := group16_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3422, none, some w3306, none, some w614, some w11, none, none,
  none, some w2, some w3421, none, some w3305, none, none, none, none, none, none, some w25,
  some w11644, none, some w11693, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w4850, some w68,
  some w196, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w5230, some w6439, some w4987, some w14, some w245, some w18472, some w4157,
  some w79, some w41, none, none, some w17, some w4986, some w15, some w258, some w6917, some w4352, none, none,
  none, none, none, some w11284, some w111, some w1373, some w297, some w12973, some w16, some w6184, none, none,
  none, none, some w73, some w22, none, some w503, none, none, none, none, none, none,
  none, some w87, some w532, some w1188, some w1484, some w734, none, none, none, none, none, none,
  some w96, some w23, some w882, none, none, none, none, none, none, none, none, some w115,
  some w35, some w7414, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w6509, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1702, none, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w17695
]
private def group16_pathWords19 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 363049100065, 0, 516560626465, 0, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 363049100050, 0, 516560626450, 0,
  0, 0, 0, 0, 0, 298089816595, 363049099795, 0, 516560626195,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 516504660325, 581592879685, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9805666865, 15727035425, 19451716385, 23211909921, 27188110113, 32285039137, 35524289313,
  40926265905, 45507564577, 0, 0, 15729124674, 19451716370, 23211909906, 27188110098, 32285039154,
  35524289298, 0, 0, 0, 0, 0, 19451716115, 23211909651, 27188109843,
  32369885715, 35524289043, 40926265875, 45474136595, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36349554980, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590070, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774151015, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774150505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1418306337, 0, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2586085221
]⟩

private def group16_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18047604638231, group16_pathWords19, 3, [0, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group16_pathWords19.checked 18047604638231 = true from checked_of_cells (cells := group16_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w2129, some w3076, some w3, some w30360, none, some w3081, some w70, some w13402, some w616, none, none,
  none, some w2, none, none, none, some w69, none, some w615, none, none, none, some w25,
  none, none, none, some w255, none, none, none, none, none, none, some w13299, none,
  some w2771, none, some w215, some w419, none, none, none, none, none, some w13330, none, none,
  none, some w5088, none, none, none, none, none, none, some w13345, none, none, none,
  none, none, none, none, none, none, none, some w13362, none, some w1753, none, none,
  none, none, none, none, none, none, none, some w4654, none, none, none, none,
  none, none, none, none, none, some w672, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w12815, some w18282, some w1995, some w1323,
  some w1980, some w15457, none, none, some w12770, some w121, some w12814, none, some w2119, some w1333, some w1997, some w3689,
  none, none, none, some w158, some w111, none, some w1432, some w2542, none, none, none, none,
  none, none, some w18203, some w18335, some w15096, some w27542, some w1587, some w1130, none, none, none, none,
  none, some w18337, some w18465, none, some w1160, some w29080, none, none, none, none, none, none,
  some w15095, some w12969, none, some w11548, none, none, none, none, none, none, none, some w15149,
  none, some w6507, none, none, none, none, none, none, none, none, none, some w15375,
  none, none, none, none, none, none, none, none, none, some w11557, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, some w4539, none, none, some w3518, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w24093, none, none, some w6865,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w24998
]
private def group16_pathWords20 : PathTable 10 := ⟨#[
  0, 182877321265, 242503424545, 298089816865, 363301714465, 0, 508225403425, 581519909665, 637105879585,
  727013884705, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 727013884690, 0, 0, 0, 298089816595, 0, 0, 0,
  581519909395, 0, 0, 0, 0, 0, 0, 371383675540, 0,
  516220950100, 0, 661982312020, 696113460820, 0, 0, 0, 0, 0,
  444580669765, 0, 0, 0, 696112343365, 0, 0, 0, 0,
  0, 0, 516220949590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 562953799015, 0, 696112465255, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 696113190520, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696112342345,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 22706357025, 27189066273, 31764087585, 36344992545,
  39819117345, 45438367793, 0, 0, 15156464034, 18630611730, 22706357010, 0, 31764087570,
  36344992530, 39819117330, 45438367794, 0, 0, 0, 18630613539, 23211909651, 0,
  31764095507, 36344994339, 0, 0, 0, 0, 0, 0, 23211485844,
  27786291860, 32265377364, 35184612948, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 27786389829, 32263809349, 0, 41373894501, 43545749829, 0, 0, 0,
  0, 0, 0, 32265376854, 35184612438, 0, 43507029078, 0, 0,
  0, 0, 0, 0, 0, 35209692519, 0, 43507074407, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43546596984,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43545748809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 1985254177,
  0, 0, 2842133281, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2017105492, 0, 0, 2721609300, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2721662311
]⟩

private def group16_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18050817475079, group16_pathWords20, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group16_pathWords20.checked 18050817475079 = true from checked_of_cells (cells := group16_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, none, some w994, none, some w6558, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  none, some w1092, none, some w4863, none, none, none, none, none, some w66, none, some w416,
  none, none, none, none, none, none, none, none, some w74, none, none, some w1304,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, some w13440, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2208, some w14956, some w1025, some w902, some w10219,
  some w80, some w449, none, none, some w183, some w2246, none, some w1043, some w917, some w10218, some w85, some w204,
  none, none, none, some w158, some w111, none, none, some w1217, none, none, none, none,
  none, none, some w264, some w168, some w1791, some w1520, some w1226, some w7411, none, none, none, none,
  none, some w308, some w1480, some w2755, none, some w6953, none, none, none, none, none, none,
  some w336, some w174, none, some w9367, none, none, none, none, none, none, none, some w385,
  some w167, some w15362, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w23547,
  none, none, none, some w250, none, some w1537, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7266, none, some w9155,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w10089
]
private def group16_pathWords21 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 434923674145, 0, 580698675745, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 581525184820, 0, 696111371860, 0, 0, 0, 0, 0,
  444690731845, 0, 581592814405, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 696108030070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108029560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18632700705, 22606682657, 27792851745, 32369885985, 36349231905,
  40926266145, 45507564593, 0, 0, 14049315234, 18632700690, 0, 27792851730, 32369885970,
  36349231890, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 36345324051, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 31769370932, 36349550900, 41373890132, 43544778324, 0, 0, 0, 0,
  0, 27793171269, 31837000517, 36349551429, 0, 43506960741, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 43506960726, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43506751847, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1167487777, 0, 0, 0,
  2271560481, 0, 2841985825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271846964, 0, 2719184468, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2841985912
]⟩

private def group16_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17777005052455, group16_pathWords21, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group16_pathWords21.checked 17777005052455 = true from checked_of_cells (cells := group16_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1981, some w8035, some w107, some w614, some w1802, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w426, none, some w4863, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w1533, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w3268, some w3385, some w2208, some w14, none, some w5001, some w1375,
  some w418, some w41, none, none, some w17, some w2246, some w15, none, none, some w246, none, some w6176,
  none, none, none, some w158, some w111, some w2537, some w297, some w2149, some w16, some w92, none, none,
  none, none, some w3527, some w22, some w7880, some w503, some w1226, some w7411, none, none, none, none,
  none, some w3832, some w532, some w3668, none, some w3174, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w2981,
  some w35, some w2992, none, none, none, none, none, none, none, none, some w3542, some w4829,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w11219
]
private def group16_pathWords22 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434910103345, 517918173745, 591152960545, 654820256305,
  702102787105, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591129704020, 0, 696111371860, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727548302200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754478385, 14908019745, 18632700705, 23211909921, 0, 31047701537, 36344965681,
  41397146657, 45507564577, 0, 0, 15729124674, 18632700690, 23211909906, 0, 0,
  36947060034, 0, 43881424194, 0, 0, 0, 18630613539, 23211909651, 27181881459,
  32369885715, 36945811059, 40926265875, 45507564579, 0, 0, 0, 0, 23245304100,
  27793174820, 30889645652, 36349554980, 41373890132, 43544778324, 0, 0, 0, 0,
  0, 28327481925, 31837065797, 36883862085, 0, 45473796677, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36881834295, 41390589287, 45471768887, 0,
  0, 0, 0, 0, 0, 0, 0, 40353534840, 45471769464,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2842112292
]⟩

private def group16_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18047587992087, group16_pathWords22, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group16_pathWords22.checked 18047587992087 = true from checked_of_cells (cells := group16_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w8663, some w4188, some w8674, some w8033, none, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w7449,
  some w2771, some w1092, some w215, some w32362, none, none, none, none, none, some w66, none, some w416,
  none, none, none, none, none, none, none, none, some w74, none, none, some w1304,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, some w13440, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w18109, none, some w1025, some w902, none,
  none, some w2302, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w168, some w1791, none, none, some w1130, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w336, none, none, some w3169, none, none, none, none, none, none, none, none,
  none, some w9368, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, some w6049, some w17433, none, none, some w1537, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4311, some w3512, none, none, some w10088,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w17447, none, none, some w17737, none, none, none, none,
  none, none, none, none, none, some w2588
]
private def group16_pathWords23 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 290034391585, 361724549665, 444584008225, 516274166305, 0, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444580669780,
  516220950100, 581525184820, 661982312020, 696112343380, 0, 0, 0, 0, 0,
  444690731845, 0, 581592814405, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 696108030070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108029560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18679825185, 0, 27792851745, 32369885985, 0,
  0, 45456261921, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793170740, 31769370932, 0, 0, 43507021396, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 0, 0, 43541436534, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 43507029351, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 1737073201, 1989493537,
  0, 0, 2841985825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704599860, 1989812532, 0, 0, 2841016372, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2016586070, 0, 0, 2719189334, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2719171943
]⟩

private def group16_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17777013309991, group16_pathWords23, 2, [0, 3, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group16_pathWords23.checked 17777013309991 = true from checked_of_cells (cells := group16_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w3868, some w3191, some w19645, some w228, some w50, none, none, none, some w25,
  none, some w4022, some w3190, some w19644, some w227, some w56, none, none, none, none, some w27, none,
  none, some w689, none, none, none, none, none, none, none, some w31, none, some w846,
  none, none, none, none, none, none, none, none, some w34, none, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, some w13450, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, some w350,
  none, none, none, none, none, some w51, some w15, some w1689, some w1846, some w360, some w124, some w88,
  none, none, none, some w158, some w111, some w1583, some w1817, some w1217, some w123, some w93, none, none,
  none, none, some w563, some w82, some w1332, some w1272, none, none, none, none, none, none,
  none, some w675, some w1402, some w5555, none, none, none, none, none, none, none, none,
  some w725, some w90, none, some w5574, none, none, none, none, none, none, none, some w781,
  some w113, some w13174, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4534, none, none, none, some w6853,
  none, none, none, none, none, none, none, none, none, some w17522
]
private def group16_pathWords24 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444685620130, 517918167970, 581587702690,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 444685619875, 517918167715,
  581587702435, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 581525189140, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637877880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 36345324321,
  0, 0, 0, 0, 0, 18630613554, 23211909906, 27792851250, 32369885490,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27792851235,
  32369885475, 36345324051, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 31769375252, 36349555220, 0, 0, 0, 0, 0, 0,
  0, 27793170757, 31837069637, 36349550917, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 43507882102, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43789867367, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164550675, 0,
  0, 0, 2271846931, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271846932
]⟩

private def group16_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18051882828303, group16_pathWords24, 3, [2, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group16_pathWords24.checked 18051882828303 = true from checked_of_cells (cells := group16_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, none, none, none, some w807, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  none, some w1092, none, some w419, none, none, none, none, none, some w66, none, some w416,
  none, none, none, none, none, none, none, none, some w74, none, none, some w1304,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, some w13440, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w1282, some w1025, some w902, some w10219,
  some w80, some w449, none, none, some w183, some w121, none, some w1043, some w917, some w10218, some w85, some w204,
  none, none, none, some w158, some w111, none, none, some w1217, none, none, none, none,
  none, none, some w264, some w168, some w1791, some w1520, none, some w1036, none, none, none, none,
  none, some w308, some w1480, some w2755, none, some w1110, none, none, none, none, none, none,
  some w336, some w174, none, some w3169, none, none, none, none, none, none, none, some w385,
  some w167, some w15362, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9969,
  none, none, none, some w250, none, some w1537, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7266, none, some w17739,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1595
]
private def group16_pathWords25 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 0, 0, 581519514145, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 581525184820, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 581592814405, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 696108030070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108029560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 23211909681, 27792851745, 32369885985, 36349231905,
  40926266145, 45507564593, 0, 0, 14049315234, 18630611730, 0, 27792851730, 32369885970,
  36349231890, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 36345324051, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 31769370932, 36349550900, 0, 43546867284, 0, 0, 0, 0,
  0, 27793171269, 31837000517, 36349551429, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 43541436534, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43506751847, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550705, 0, 0, 0,
  2271560481, 0, 2841985825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271846964, 0, 2719192660, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2721339000
]⟩

private def group16_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17778078663207, group16_pathWords25, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group16_pathWords25.checked 17778078663207 = true from checked_of_cells (cells := group16_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w6547, some w8035, some w1592, some w614, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, some w419, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1233, some w1297, some w350,
  some w79, some w41, none, none, some w17, some w121, some w15, none, none, some w360, none, some w456,
  none, none, none, some w158, some w111, some w368, some w297, some w4159, some w16, some w92, none, none,
  none, none, some w156, some w22, some w622, some w2336, none, some w1036, none, none, none, none,
  none, some w191, some w532, some w2337, none, some w1110, none, none, none, none, none, none,
  some w222, some w23, none, some w1377, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5492, some w193, some w5788, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1991, some w427, none, none, none, none, none, none, none, none,
  none, some w2530
]
private def group16_pathWords26 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444685625905, 517918173745, 581519452465, 654820256305,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 696113460820, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792851505, 32369885745, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  36345324306, 0, 43914847554, 0, 0, 0, 18630613539, 23211909651, 27792851475,
  32369885715, 36349231635, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 31769375012, 36345295140, 0, 43546867284, 0, 0, 0, 0,
  0, 27792708165, 31837065797, 36349088325, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271580961, 2557891617, 2744538145, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2468632184,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883625
]⟩

private def group16_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18052956570135, group16_pathWords26, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group16_pathWords26.checked 18052956570135 = true from checked_of_cells (cells := group16_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w937, some w1631, some w603, some w70, some w110, some w13, none, none,
  none, some w2, none, none, none, some w69, none, some w12, none, none, none, some w25,
  none, none, none, some w255, none, none, none, none, none, none, some w77, none,
  none, some w1092, none, none, none, none, none, none, none, some w66, none, some w416,
  none, some w1151, none, none, none, none, none, none, some w74, none, none, some w1304,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, some w8739, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w1156, some w1025, some w902, some w10219,
  some w80, some w449, none, none, some w183, some w51, some w1174, some w1043, some w917, some w10218, some w85, some w204,
  none, none, none, some w158, some w111, none, some w1432, some w1217, none, none, none, none,
  none, none, some w264, some w168, some w1791, some w1520, none, none, none, none, none, none,
  none, some w308, some w1480, some w2755, none, some w3683, none, none, none, none, none, none,
  some w336, some w174, none, some w2818, none, none, none, none, none, none, none, some w385,
  some w167, some w15364, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, some w11145, some w1537, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1868, some w1595, none, none, none, none, none, none, none, none,
  none, some w10055
]
private def group16_pathWords27 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390167585, 444685629985, 517918177825, 581519909665, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  581519909395, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 581525184820, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 581592814405, 0, 696108287845, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 696108030070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108275320, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211885345, 27792851745, 32369885985, 36349231905,
  40926266145, 45507564593, 0, 0, 14049315234, 18630613554, 23211885330, 27792851730, 32369885970,
  36349231890, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  31764095507, 36345324051, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 31769370932, 36349550900, 0, 0, 0, 0, 0, 0,
  0, 27793171269, 31837000517, 36349551429, 0, 43541694309, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 43506767990, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43506767207, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 2522102305, 2841985825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587121272,
  2721339000, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719171945
]⟩

private def group16_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18054030311975, group16_pathWords27, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group16_pathWords27.checked 18054030311975 = true from checked_of_cells (cells := group16_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w797, none, some w721, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  none, some w97, none, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1093, none, some w758,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w369, some w14, some w1688, none, some w914,
  some w80, some w982, none, none, some w183, some w377, some w15, some w1550, none, some w988, some w85, some w1015,
  none, none, none, some w1269, some w111, none, none, some w2150, none, none, none, none,
  none, none, some w1617, some w168, some w1322, some w9311, some w343, some w8638, none, none, none, none,
  none, some w752, some w169, some w1848, none, some w1100, none, none, none, none, none, none,
  some w862, some w9296, some w1175, some w1195, none, none, none, none, none, none, none, some w1053,
  some w167, none, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2524,
  none, some w149, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9991, none, some w3956, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w17563
]
private def group16_pathWords28 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434926880545, 0, 591149754145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 18630681377, 23211909921, 27173422881, 0, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315234, 18630681362, 23211909906, 27182930034, 0,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 23211909651, 0,
  0, 36946011459, 0, 0, 0, 0, 0, 0, 23212990772,
  27793170740, 32373871444, 36946011444, 41390601812, 45507285844, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 36400403269, 0, 45507285829, 0, 0, 0,
  0, 0, 0, 32373871446, 36400403286, 40921805910, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1135183649, 0, 1737073441, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1738154292, 0, 2275025204, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2305954646
]⟩

private def group16_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18056177861415, group16_pathWords28, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group16_pathWords28.checked 18056177861415 = true from checked_of_cells (cells := group16_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w704, some w797, none, some w721, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w265, some w4412, none, some w790, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1093, none, some w758,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w369, some w14, some w18274, none, some w914,
  some w80, some w982, none, none, some w183, some w377, some w15, some w1550, none, some w988, some w85, some w1015,
  none, none, none, some w1269, some w111, none, none, some w2150, none, none, none, none,
  none, none, some w1617, some w168, some w6128, some w10228, some w1403, some w29882, none, none, none, none,
  none, some w1870, some w169, some w1848, none, some w1100, none, none, none, none, none, none,
  some w1977, some w11436, some w1175, some w7990, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2524,
  none, none, none, some w250, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3956, none, some w3817,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1595
]
private def group16_pathWords29 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361691126305, 434926880545, 0, 591149754145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 582406452820, 0, 728116573780, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 18630681377, 23211909921, 27182929697, 0, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315234, 18630681362, 23211909906, 27182930034, 0,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 23211909651, 0,
  0, 36946011459, 0, 0, 0, 0, 0, 0, 23212990772,
  27793170740, 32650638932, 36895274580, 40921806420, 45485209172, 0, 0, 0, 0,
  0, 27810468677, 32373871429, 36400403269, 0, 45507285829, 0, 0, 0,
  0, 0, 0, 32650638422, 36895274070, 40921805910, 45485208662, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1135183649, 0, 0, 0,
  2271560481, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2275025204, 0, 2844205364, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2721339000
]⟩

private def group16_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18056177865255, group16_pathWords29, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group16_pathWords29.checked 18056177865255 = true from checked_of_cells (cells := group16_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w84, none, some w721, some w110, some w13, none, none,
  none, some w2, none, some w83, none, none, none, some w12, none, none, none, some w25,
  none, some w322, none, none, none, none, none, none, none, none, some w77, none,
  none, some w97, none, none, none, none, none, none, none, some w66, none, some w967,
  none, none, none, none, none, none, none, none, some w74, some w1093, none, some w758,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w369, some w202, some w2442, none, some w914,
  some w80, some w982, none, none, some w183, some w377, some w203, some w2494, none, some w988, some w85, some w1015,
  none, none, none, some w1269, some w1120, some w7321, none, some w2150, none, none, none, none,
  none, none, some w1617, some w168, none, some w407, some w343, none, none, none, none, none,
  none, some w1870, some w169, some w1848, some w2299, some w1100, none, none, none, none, none, none,
  some w1977, some w11436, some w1175, some w7990, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w250, none, some w1944, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5776, none, some w14831, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1595
]
private def group16_pathWords30 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434991899425, 0, 591149754145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 591129692005, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 18630681377, 22675039009, 27187061537, 0, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315234, 18630681362, 22675038994, 27187061522, 0,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 22675038739, 27187061267,
  0, 36946011459, 0, 0, 0, 0, 0, 0, 23212990772,
  27793170740, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27810468677, 32373871429, 36400403269, 41373878117, 45507285829, 0, 0, 0,
  0, 0, 0, 32650638422, 36895274070, 40921805910, 45485208662, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2271560481, 0, 2844214049, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2267100246, 0, 2842834006, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2721339000
]⟩

private def group16_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18056178123303, group16_pathWords30, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group16_pathWords30.checked 18056178123303 = true from checked_of_cells (cells := group16_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w994, none, some w1859, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w1162,
  none, some w426, none, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1093, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w369, some w14, some w302, none, some w914,
  some w80, some w982, none, none, some w183, some w377, some w15, some w303, none, some w988, some w85, some w1015,
  none, none, none, some w1269, some w111, some w1121, none, none, none, none, none, none,
  none, none, some w1617, some w12858, some w1322, some w12997, some w1226, none, none, none, none, none,
  none, some w752, some w169, some w1848, none, none, none, none, none, none, none, none,
  some w862, some w9296, some w2762, none, none, none, none, none, none, none, none, some w1521,
  some w167, none, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9096,
  none, some w8393, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9991, none, some w3956, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6406
]
private def group16_pathWords31 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434923674145, 0, 590395750945, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 591129704020, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 18630681377, 23211909921, 27238441761, 0, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315234, 18630681362, 23211909906, 27238441746, 0,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 23211909651, 27238441491,
  0, 0, 0, 0, 0, 0, 0, 0, 23212990772,
  27239522612, 32373871444, 36400403284, 41373890132, 0, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 36400403269, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36400403286, 41373877622, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1165599521, 0, 1702470433, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1738154292, 0, 2275025204, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309100374
]⟩

private def group16_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18056178451239, group16_pathWords31, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group16_pathWords31.checked 18056178451239 = true from checked_of_cells (cells := group16_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w797, none, some w721, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  none, some w1092, none, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1093, none, some w758,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w369, some w14, some w1025, some w4789, some w914,
  some w80, some w982, none, none, some w183, some w377, some w15, some w1043, none, some w988, some w85, some w1015,
  none, none, none, some w1269, some w111, none, none, some w1217, none, none, none, none,
  none, none, some w1617, some w12860, some w1791, some w13018, some w343, some w8622, none, none, none, none,
  none, some w1870, some w169, some w1848, none, some w1100, none, none, none, none, none, none,
  some w1977, some w11436, some w1175, some w7990, none, none, none, none, none, none, none, some w385,
  some w167, some w2450, none, none, none, none, none, none, none, none, some w455, some w8621,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, some w2327, some w2165, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24588, some w14821, none, none, none, none, none, none, none, none,
  none, some w14751
]
private def group16_pathWords32 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434926880545, 0, 591149754145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 581525184820, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 18630681377, 23211909921, 27792851745, 32368769569, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315234, 18630681362, 23211909906, 27792851730, 0,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 23211909651, 0,
  0, 36345324051, 0, 0, 0, 0, 0, 0, 23212990772,
  27271831860, 31769370932, 36866302260, 41390601812, 45456236852, 0, 0, 0, 0,
  0, 27810468677, 32373871429, 36400403269, 0, 45507285829, 0, 0, 0,
  0, 0, 0, 32650638422, 36895274070, 40921805910, 45485208662, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43506751879, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 45453873784,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 2539995937, 2739234593, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2504200824,
  2840867448, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735896153
]⟩

private def group16_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18060472828455, group16_pathWords32, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group16_pathWords32.checked 18060472828455 = true from checked_of_cells (cells := group16_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w704, none, some w603, some w1859, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w265, some w4412, none, some w419, none, none, none, none, none, some w66, none, some w416,
  none, none, none, none, none, none, none, none, some w74, some w1093, none, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, some w5363, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, none, none, some w902, some w914,
  none, some w982, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w6128, some w1520, none, some w1036, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w385,
  none, some w2763, none, none, none, none, none, none, none, none, none, some w161,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4747,
  none, none, some w9129, some w250, none, some w1537, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3512, some w3956, none, some w1943,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4973, none, some w2588, none, none, none, none, none, none,
  none, none, none, some w1595
]
private def group16_pathWords33 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361691126305, 0, 517918177825, 590395750945, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 582406452820, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 581592814405, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108018040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 0, 0, 32369885985, 36899734305,
  0, 45489668897, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 32650638932, 36349550900, 0, 43546867284, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 0, 43541424519, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164415777, 0, 0, 2036679457,
  2271560481, 0, 2841985825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1989812532, 2275025204, 0, 2744677972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309100391, 0, 2719171943,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2721339000
]⟩

private def group16_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18065841476135, group16_pathWords33, 2, [0, 3, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group16_pathWords33.checked 18065841476135 = true from checked_of_cells (cells := group16_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells34 : List (Option (WordWitness 10)) := [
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
  some w1640, none, some w1814, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3377
]
private def group16_pathWords34 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 0, 0, 1451860769, 0, 1985258273,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2019758661
]⟩

private def group16_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451381899799, group16_pathWords34, 3, [0, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group16_pathWords34.checked 18451381899799 = true from checked_of_cells (cells := group16_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w1774, some w5312, some w3, some w3555, none, some w2361, some w2559, some w152, some w5094, none, none,
  none, some w2, some w3554, none, some w2360, none, some w151, none, none, none, none, none,
  none, none, none, some w1956, none, some w5093, none, none, none, none, some w5320, none,
  none, none, none, some w135, none, none, none, none, none, some w5325, some w31069, some w19635,
  none, some w1680, none, none, none, none, none, none, some w5332, none, none, none,
  none, none, none, none, none, none, none, some w5340, none, some w19895, none, none,
  none, none, none, none, none, none, some w5625, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w14874, some w26049, some w2881, some w14, none, some w18508, some w2983,
  some w4605, some w7980, none, none, some w5796, some w2880, some w15, none, some w18507, some w2982, some w4604, none,
  none, none, none, some w134, some w2330, none, some w2808, some w27759, none, some w29472, none, none,
  none, none, some w6102, some w9236, some w1643, some w18610, none, some w474, none, none, none, none,
  none, some w6113, some w27336, some w27743, none, some w3069, none, none, none, none, none, none,
  some w27337, some w7915, none, none, none, none, none, none, none, none, none, some w27892,
  some w5278, some w29471, none, none, none, none, none, none, none, none, some w28265, some w29446,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w4306, none, some w1814, some w24476, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w24123, some w24350, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24358
]
private def group16_pathWords35 : PathTable 10 := ⟨#[
  0, 178365221425, 250272516385, 298089816865, 363621475105, 0, 517984314145, 581519970865, 654820287265,
  705825378865, 0, 0, 0, 298089816850, 363621475090, 0, 517984314130, 0,
  654820287250, 0, 0, 0, 0, 0, 0, 0, 0,
  581519970835, 0, 705825378835, 0, 0, 0, 0, 371390026660, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444682287685, 517846836325, 581482748485, 0, 700391650885, 0, 0, 0, 0,
  0, 0, 517846836310, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 588967986535, 0, 705820699015, 0, 0,
  0, 0, 0, 0, 0, 0, 627394762360, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147823665, 15643150625, 20024091425, 23211909921, 0, 32374022945, 36947976993,
  40926225185, 44114086177, 0, 0, 15642032274, 20024091410, 23211909906, 0, 32374022930,
  36947976978, 40926225170, 0, 0, 0, 0, 18630611475, 22657143315, 0,
  31764156947, 36344336915, 0, 44131979795, 0, 0, 0, 0, 23211877284,
  27792642980, 32365426260, 36342671780, 0, 43798525524, 0, 0, 0, 0,
  0, 27792652869, 32365426245, 36342766149, 0, 43798525509, 0, 0, 0,
  0, 0, 0, 32365427270, 36810499158, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36810499175, 39212172647, 44127299975, 0,
  0, 0, 0, 0, 0, 0, 0, 39212172920, 44113793688,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416071457, 0, 1985258273,
  2309251873, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2022848069, 2300655173, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2300814439
]⟩

private def group16_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451851670023, group16_pathWords35, 3, [0, 4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group16_pathWords35.checked 18451851670023 = true from checked_of_cells (cells := group16_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w1774, some w5312, some w3, none, some w84, none, some w2559, some w152, some w5094, none, none,
  none, some w2, none, some w83, none, none, some w151, none, none, none, none, none,
  none, none, none, some w1956, none, some w5093, none, none, none, none, some w5320, some w30598,
  none, none, none, some w135, none, none, none, none, none, some w5325, none, some w11710,
  none, none, none, none, none, none, none, none, some w5332, some w31503, none, some w1254,
  none, none, none, none, none, none, none, some w5340, none, none, none, none,
  none, none, none, none, none, none, some w5625, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w18010, some w26045, some w274, some w202, some w302, some w6464, some w290,
  some w4602, some w7980, none, none, some w5796, some w273, some w203, some w303, none, some w292, some w5030, none,
  none, none, none, some w134, some w11299, some w1311, some w2808, some w18597, none, some w29464, none, none,
  none, none, some w26538, some w9236, none, none, none, some w474, none, none, none, none,
  none, some w6113, some w5818, some w18666, some w13068, some w2217, none, none, none, none, none, none,
  some w6469, some w7915, some w28266, some w2082, none, none, none, none, none, none, none, some w27891,
  some w5278, none, none, none, none, none, none, none, none, none, some w28264, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4312, none, some w12565, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w14645
]
private def group16_pathWords36 : PathTable 10 := ⟨#[
  0, 178365221425, 250272516385, 298089816865, 0, 434991899425, 0, 581519970865, 654820287265,
  705825378865, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 0, 0, 0,
  581519970835, 0, 705825378835, 0, 0, 0, 0, 371390026660, 435814536100,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444682287685, 0, 588967987045, 0, 0, 0, 0, 0, 0,
  0, 0, 517846836310, 588967987030, 0, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 588967986535, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 627394762360, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147758129, 15642102049, 18648507169, 22675039009, 27238441761, 31764156977, 36344996641,
  40925176609, 44114086177, 0, 0, 15642032274, 18648507154, 22675038994, 27238441746, 0,
  36344996626, 40925176594, 0, 0, 0, 0, 18630611475, 23207776787, 27186991635,
  31764156947, 36327559699, 0, 44115202579, 0, 0, 0, 0, 23497675684,
  27792642980, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27792652869, 32365427269, 36813031269, 39212173157, 43774478149, 0, 0, 0,
  0, 0, 0, 32365585494, 36810499158, 39212173142, 43798525014, 0, 0,
  0, 0, 0, 0, 0, 36810499159, 39212172647, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 39212172664, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1733600033, 0,
  2270470945, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2300814422
]⟩

private def group16_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451852444167, group16_pathWords36, 3, [0, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group16_pathWords36.checked 18451852444167 = true from checked_of_cells (cells := group16_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w1774, some w5312, some w3, some w30411, some w84, some w5612, some w2559, some w152, some w5094, none, none,
  none, some w2, none, some w83, none, none, some w151, none, none, none, none, none,
  some w30410, none, some w4024, some w1956, some w3725, some w5093, none, none, none, none, some w5320, none,
  none, none, some w62, some w135, none, none, none, none, none, some w5325, none, some w11710,
  some w19745, none, none, none, none, none, none, none, some w5332, none, some w260, some w1254,
  none, none, none, none, none, none, none, some w5340, some w3879, none, none, none,
  none, none, none, none, none, none, some w5625, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4766, none, none, none, some w5541, some w290,
  some w5036, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2808, some w4791, some w18991, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w18544,
  some w5278, none, none, none, none, none, none, none, none, none, some w6142, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23435, none,
  none, none, some w1814, some w14631, some w7805, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23973, some w24274,
  some w24881, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24351, some w17641, none, none, none, none, none, none, none,
  none, none, some w17603
]
private def group16_pathWords37 : PathTable 10 := ⟨#[
  0, 178365221425, 250272516385, 298089816865, 371324453425, 434991899425, 508226535985, 581519970865, 654820287265,
  705825378865, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371324453395, 0, 508226535955,
  581519970835, 662589374995, 705825378835, 0, 0, 0, 0, 371390026660, 0,
  0, 0, 662249698900, 700391650900, 0, 0, 0, 0, 0,
  444682287685, 0, 588967987045, 653392496485, 0, 0, 0, 0, 0,
  0, 0, 517846836310, 0, 662249698390, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 588967986535, 653392495975, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 627394762360, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15642032161, 0, 0, 0, 31764158497, 36344996641,
  41411835937, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  31764156947, 36344998179, 41411835939, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 34917205351, 39212172647, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 39252678264, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 977766689, 0, 0, 0, 1985258273,
  2269811249, 2557780769, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1957265939, 2269811219, 2588377619, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2300656199, 2552314439, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2450760824
]⟩

private def group16_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451856114183, group16_pathWords37, 2, [0, 2, 6, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group16_pathWords37.checked 18451856114183 = true from checked_of_cells (cells := group16_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w1488, some w13272, some w1235, some w415, some w1262, none, some w7476, none, some w19902, none, none,
  none, some w1234, none, some w1261, none, some w7475, none, some w19901, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, none, none,
  none, none, none, some w67, none, none, none, none, none, some w1471, none, none,
  none, none, none, none, none, none, none, none, some w1492, none, none, some w700,
  none, none, none, none, none, none, none, some w1493, none, none, none, none,
  none, none, none, none, none, none, some w1530, some w1665, none, none, none, none,
  none, none, none, none, none, some w1563, none, none, none, none, none, none,
  none, none, none, none, none, some w2877, some w4136, some w2804, some w12826, some w3154, some w1976, some w15210,
  some w10305, some w1335, none, none, some w12766, some w2879, none, some w3271, some w1975, some w15209, some w10304, some w1348,
  none, none, none, none, some w280, some w554, none, none, some w16, some w92, none, none,
  none, none, none, none, none, none, some w162, some w365, none, none, none, none,
  none, some w3394, some w2445, none, none, some w1675, none, none, none, none, none, none,
  some w3835, some w2602, some w1708, some w2551, none, none, none, none, none, none, none, some w3667,
  some w2345, some w3415, none, none, none, none, none, none, none, none, some w4169, some w2347,
  none, none, none, none, none, none, none, none, none, some w4621, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17383, none, none, none, some w17827, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w8451
]
private def group16_pathWords38 : PathTable 10 := ⟨#[
  0, 157463045425, 229370340385, 320385471265, 371390562865, 444690879265, 0, 591169737505, 0,
  706932527905, 0, 0, 0, 320385471250, 0, 444690879250, 0, 591169737490,
  0, 706932527890, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690866485, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517984097110, 0, 0, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 591164159335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662533527160, 726958036600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 704931784585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9823544625, 14335644705, 19737760545, 23211910177, 27792790305, 32374018849, 36850520865,
  41413923617, 45507433249, 0, 0, 14335646274, 19737760530, 0, 27792790290, 32374018834,
  36850520850, 41413923602, 45507433234, 0, 0, 0, 0, 23211885075, 27793179155,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 0,
  0, 0, 0, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27792777525, 32374006069, 0, 0, 45507420469, 0, 0, 0,
  0, 0, 0, 32367579990, 36947759958, 40923960150, 45507421014, 0, 0,
  0, 0, 0, 0, 0, 36844942695, 41408345447, 45434877287, 0,
  0, 0, 0, 0, 0, 0, 0, 39763269240, 44058236536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44060469129, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073697, 0,
  0, 0, 2759217953, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2839679830
]⟩

private def group16_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18178584625943, group16_pathWords38, 3, [0, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group16_pathWords38.checked 18178584625943 = true from checked_of_cells (cells := group16_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1713, some w19475, none, some w70, some w152, some w11, none, none,
  some w26, some w2, some w1712, some w19474, none, some w69, some w151, some w50, none, none, none, none,
  some w195, some w2552, none, none, none, some w0, none, none, none, none, some w27, some w782,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  none, some w825, none, none, none, none, none, none, some w34, some w906, none, some w10463,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w18225, some w3396, some w320, some w290,
  some w4602, some w41, none, none, some w1477, some w273, some w18224, some w3395, some w328, some w292, some w5030, some w88,
  none, none, none, none, some w280, some w2595, none, none, some w16, some w333, none, none,
  none, none, some w1582, some w82, none, none, none, none, none, none, none, none,
  none, some w239, some w86, none, none, some w3172, none, none, none, none, none, none,
  some w232, some w90, some w3166, some w11567, none, none, none, none, none, none, none, some w1552,
  some w113, none, none, none, none, none, none, none, none, none, some w1745, some w114,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14474, none, none, some w7259,
  none, none, none, some w2488, none, none, none, none, none, some w12523, none, none,
  none, some w5794, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6867
]
private def group16_pathWords39 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390194465, 435814703905, 0, 581519909665, 654820287265,
  728121033265, 0, 0, 251665994770, 298089816850, 371390194450, 435814703890, 0, 581519909650,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562835, 435815072275, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 700638136150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23497843489, 27792810785, 31764095777, 36344996641,
  40925176609, 45507564577, 0, 0, 15729120274, 18648507154, 23497843474, 27792810770, 31764095762,
  36344996626, 40925176594, 45507564562, 0, 0, 0, 0, 23211885075, 27238416915,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207764,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 0, 43776575333, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41391572342, 43776575318, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070018, 0, 0, 1733600018,
  0, 0, 0, 2844218386, 0, 0, 0, 0, 0,
  1737048595, 0, 0, 0, 2844218387, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2736866678
]⟩

private def group16_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18453462794783, group16_pathWords39, 3, [1, 2, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group16_pathWords39.checked 18453462794783 = true from checked_of_cells (cells := group16_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1713, some w1927, none, some w1752, some w152, some w11, none, none,
  none, some w2, some w1712, some w1926, none, some w1751, some w151, none, none, none, none, none,
  some w195, some w2552, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, none, none, none, none, none, none, some w4, none, some w2265,
  none, some w178, none, none, none, none, none, none, some w5, some w11725, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w2250, some w1790, some w320, some w11453,
  some w3167, some w1772, none, none, some w17, some w273, some w2331, some w1762, some w328, some w11452, some w3290, some w1748,
  none, none, none, none, some w280, some w2595, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, some w2391, some w5853, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, some w8377, none, none,
  none, none, none, none, some w24878, none, none, none, none, none, none, none,
  none, none, some w24877
]
private def group16_pathWords40 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390194465, 435043201825, 0, 591167648545, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 371390194450, 435043201810, 0, 591167648530,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 435815072275, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591164159845, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 591164159830, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 22726341409, 27189080865, 31764095777, 36947981089,
  41411834657, 45438366497, 0, 0, 15729124674, 18648507154, 22726341394, 27189080850, 31764095762,
  36947981074, 41411834642, 45438366482, 0, 0, 0, 0, 23211885075, 27238416915,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36844943205, 41408345957, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 615089969, 0, 0, 0, 0, 0,
  0, 2588242721, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2588242706
]⟩

private def group16_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18453462925847, group16_pathWords40, 3, [0, 1, 8]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group16_pathWords40.checked 18453462925847 = true from checked_of_cells (cells := group16_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells41 : List (Option (WordWitness 10)) := [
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
  some w1702, some w4966, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6048
]
private def group16_pathWords41 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 0, 0, 1418306337, 1699246881, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1731893317
]⟩

private def group16_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451331695127, group16_pathWords41, 3, [0, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group16_pathWords41.checked 18451331695127 = true from checked_of_cells (cells := group16_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w1774, some w5312, some w3, some w1713, some w1927, none, some w1752, some w152, some w5094, none, none,
  none, some w2, some w1712, some w1926, none, some w1751, some w151, none, none, none, none, none,
  none, none, none, some w1956, none, some w5093, none, none, none, none, some w5320, none,
  none, none, none, some w135, none, none, none, none, none, some w5325, none, none,
  none, none, none, none, none, none, none, none, some w5332, some w19631, none, none,
  none, none, none, none, none, none, none, some w5340, none, none, none, none,
  none, none, none, none, none, none, some w5625, some w1381, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w18011, some w18049, some w2117, some w2250, some w1790, some w320, some w1765,
  some w3167, some w1772, none, none, some w5796, some w51, some w2331, some w1762, some w328, some w1743, some w3290, some w1748,
  none, none, none, some w134, none, none, some w2808, some w1574, none, some w7981, none, none,
  none, none, some w6102, some w9236, none, some w2294, none, some w2083, none, none, none, none,
  none, some w6113, some w5818, some w18581, none, some w29480, none, none, none, none, none, none,
  some w6469, some w27665, none, none, none, none, none, none, none, none, none, some w6134,
  some w5278, some w2346, none, none, none, none, none, none, none, none, some w6142, some w13182,
  none, none, none, none, none, none, none, none, none, some w19137, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5777, none, some w5507, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25283
]
private def group16_pathWords42 : PathTable 10 := ⟨#[
  0, 178365221425, 250272516385, 298089816865, 371390194465, 435043201825, 0, 591167648545, 654820287265,
  705825378865, 0, 0, 0, 298089816850, 371390194450, 435043201810, 0, 591167648530,
  654820287250, 0, 0, 0, 0, 0, 0, 0, 0,
  581519970835, 0, 705825378835, 0, 0, 0, 0, 371390026660, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444682287685, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517846836310, 580645397590, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 588967986535, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 627394762360, 700391380600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11178174257, 14870161697, 18630289697, 22726341409, 27189080865, 31764095777, 36848431905,
  41411834657, 45438366497, 0, 0, 15642032274, 18630613554, 22726341394, 27189080850, 31764095762,
  36848431890, 41411834642, 45438366482, 0, 0, 0, 18630611475, 0, 0,
  31764156947, 36344992275, 0, 44114086179, 0, 0, 0, 0, 23211877284,
  27792642980, 0, 36810487380, 0, 45400421972, 0, 0, 0, 0,
  0, 27792652869, 32365427269, 36290337349, 0, 44176586597, 0, 0, 0,
  0, 0, 0, 32365585494, 36290335830, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36813030759, 39212172647, 43774461287, 0,
  0, 0, 0, 0, 0, 0, 0, 39252678264, 43798255224,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44114063657, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271562017, 0, 2757128993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2761036664
]⟩

private def group16_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18453999272455, group16_pathWords42, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group16_pathWords42.checked 18453999272455 = true from checked_of_cells (cells := group16_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells43 : List (Option (WordWitness 10)) := [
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
  some w5207, none, none, some w1296, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631
]
private def group16_pathWords43 : PathTable 10 := ⟨#[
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
  2271847201, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637
]⟩

private def group16_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18459904983575, group16_pathWords43, 3, [0, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group16_pathWords43.checked 18459904983575 = true from checked_of_cells (cells := group16_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w592, some w1927, none, some w1752, some w2615, some w13, none, none,
  none, none, some w591, some w1926, none, some w1751, none, some w12, none, none, none, some w25,
  none, some w322, none, none, some w541, none, none, none, none, none, some w77, none,
  none, some w426, none, none, none, none, none, none, none, some w66, none, some w967,
  none, none, none, none, none, none, none, none, some w74, some w3435, some w5626, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w2250, some w1142, none, some w7364,
  some w80, some w449, none, none, some w183, none, some w2331, some w1128, none, some w15235, some w85, some w204,
  none, none, none, some w158, some w1120, some w1789, none, some w957, some w2079, none, none, none,
  none, none, some w264, some w168, none, some w1522, some w1226, none, none, none, none, none,
  none, some w308, some w169, some w5833, some w7940, none, none, none, none, none, none, none,
  some w336, some w174, some w8579, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6049, none, some w250, some w24711, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3957, some w1670, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4318
]
private def group16_pathWords44 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 371390563105, 435043201825, 0, 591167648545, 654820287025,
  728121033505, 0, 0, 0, 0, 371390563090, 435043201810, 0, 591167648530,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591129704020, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 591129692005, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129703510, 654765630550, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 22726341409, 27793179425, 0, 36344996401,
  40926266145, 45507564593, 0, 0, 14049315234, 0, 22726341394, 27793179410, 0,
  36947978034, 40926266130, 45507564594, 0, 0, 0, 18630613539, 22675038739, 27186993699,
  0, 36344996371, 40926267939, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36945753684, 41373890132, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945606469, 40922851909, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373889622, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073201, 0,
  2271560481, 2557692449, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309108822, 2585867350, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585867384
]⟩

private def group16_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18313876226599, group16_pathWords44, 3, [0, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group16_pathWords44.checked 18313876226599 = true from checked_of_cells (cells := group16_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w592, none, none, none, some w152, some w13, none, none,
  none, some w2, some w591, none, none, none, some w151, some w12, none, none, none, some w25,
  some w744, none, none, none, some w541, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, some w1557, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1716, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1844, some w2116, some w342, some w7860, some w1142, some w7885, some w290,
  some w80, some w1334, none, none, some w183, some w349, some w7316, some w1128, some w7348, some w292, some w85, some w1358,
  none, none, none, some w1431, some w9216, none, some w7350, some w957, some w7396, none, none, none,
  none, none, some w1968, some w168, some w2389, none, none, none, none, none, none, none,
  none, some w2332, some w169, some w4161, none, none, none, none, none, none, none, none,
  some w1847, some w174, none, none, none, none, none, none, none, none, none, some w1979,
  some w167, some w2548, none, none, none, none, none, none, none, none, some w1904, some w161,
  none, none, none, none, none, none, none, none, none, some w1998, none, none,
  none, none, none, none, none, none, none, none, none, some w11038, none, none,
  none, none, none, none, some w2430, some w11234, none, none, none, none, none, none,
  none, none, some w6860, some w11233, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w24941
]
private def group16_pathWords45 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390563105, 0, 0, 0, 654820287265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 0, 0, 0,
  654820287250, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 509115241285, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982041735, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434087473, 14049384993, 18631729953, 23229776673, 27793179425, 31819711265, 36344996641,
  40926266145, 45506446113, 0, 0, 14049315234, 18631729938, 23229776658, 27793179410, 31819711250,
  36344996626, 40926266130, 45506446098, 0, 0, 0, 18631729683, 22658261523, 0,
  32318464531, 36344996371, 40908399123, 0, 0, 0, 0, 0, 23229767988,
  27793170740, 31819702580, 0, 0, 0, 0, 0, 0, 0,
  0, 28078904133, 32373871429, 36945605733, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871430, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605735, 41373877607, 43506751111, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877608, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751113, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714630193, 0, 0, 0, 0, 0,
  0, 2556773153, 2844148513, 0, 0, 0, 0, 0, 0,
  0, 0, 2556773138, 2844148498, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719172233
]⟩

private def group16_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18588820857383, group16_pathWords45, 3, [0, 1, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group16_pathWords45.checked 18588820857383 = true from checked_of_cells (cells := group16_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w30070, none, some w3, none, none, none, none, some w152, none, none, none,
  some w19354, some w2, none, some w5610, some w6552, some w5078, some w151, some w19898, none, none, none, some w6973,
  none, some w5889, some w6199, some w5077, some w6217, some w19897, none, none, none, none, some w30423, some w344,
  none, none, some w598, some w461, none, none, none, none, none, some w30725, none, none,
  none, none, none, none, none, none, none, none, some w31065, none, none, none,
  none, none, none, none, none, none, none, some w31498, some w6211, none, none, none,
  none, none, none, none, none, none, some w31760, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w26043, some w139, some w14, none, none, some w290,
  some w2985, none, none, none, some w436, some w6892, some w15, some w6460, some w7344, some w292, some w6950, some w15413,
  none, none, none, some w5801, none, some w6461, some w6465, some w8536, some w6160, some w15414, none, none,
  none, none, some w26484, some w11334, some w895, some w12989, some w2986, some w1009, none, none, none, none,
  none, some w400, some w27331, none, some w1057, some w1203, none, none, none, none, none, none,
  some w479, some w27879, some w7392, none, none, none, none, none, none, none, none, some w662,
  some w28450, none, none, none, none, none, none, none, none, none, some w711, none,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w24472, some w17674, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24794
]
private def group16_pathWords46 : PathTable 10 := ⟨#[
  0, 153080985745, 0, 298089816865, 0, 0, 0, 0, 654820287265,
  0, 0, 0, 250272516370, 298089816850, 0, 444690878770, 508226535730, 581519970610,
  654820287250, 705825378610, 0, 0, 0, 320385470755, 0, 444690878755, 508226535715,
  581519970595, 662589374755, 705825378595, 0, 0, 0, 0, 371389965220, 444690800980,
  0, 0, 662265427540, 700643309140, 0, 0, 0, 0, 0,
  444681304645, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517831107670, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 588716328295, 653140837735, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 623368230520, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 15642032273, 18630613553, 23211909921, 0, 0, 36344996641,
  40926267953, 0, 0, 0, 15729124626, 20024091922, 23211909906, 27793179922, 31764158482,
  36344996626, 41411835922, 44114086162, 0, 0, 0, 20024091923, 0, 27793179923,
  31764158483, 36344998163, 41411835923, 44114086163, 0, 0, 0, 0, 23211873188,
  27793174868, 32373940564, 36344767396, 41390995028, 43790136916, 0, 0, 0, 0,
  0, 27793175061, 32364444229, 0, 41391589221, 43790206821, 0, 0, 0,
  0, 0, 0, 32373940566, 36794770518, 40821302358, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 40822785383, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2309247282, 2557890866, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586924664
]⟩

private def group16_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451585319495, group16_pathWords46, 3, [1, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group16_pathWords46.checked 18451585319495 = true from checked_of_cells (cells := group16_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w10370, some w4834, some w3, none, some w15553, none, some w2091, some w152, some w2620, none, none,
  none, some w2, none, none, none, some w2090, some w151, some w2619, none, none, none, some w25,
  none, some w2034, none, some w2045, some w541, none, none, none, none, none, some w13303, none,
  none, some w97, none, some w419, none, none, none, none, none, some w13331, none, none,
  none, none, none, none, none, none, none, none, some w13348, some w15623, some w2266, none,
  none, none, none, none, none, none, none, some w13380, none, none, none, none,
  none, none, none, none, none, none, some w13400, some w32662, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w26039, none, none, some w3974, none, some w290,
  some w18816, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w18287, none, some w957, some w6159, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w13011, some w8573, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w18814, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w9959, none,
  none, some w17359, none, some w14634, some w17720, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1385, none, some w14635,
  some w24873, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w24370, some w24543, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24566
]
private def group16_pathWords47 : PathTable 10 := ⟨#[
  0, 181553039665, 247084698145, 298089816865, 0, 435036981025, 0, 581519971105, 654820287265,
  705825379105, 0, 0, 0, 298089816850, 0, 0, 0, 581519971090,
  654820287250, 705825379090, 0, 0, 0, 298089816595, 0, 435043201555, 0,
  591167648275, 654820286995, 0, 0, 0, 0, 0, 371390091940, 0,
  0, 591146415700, 0, 696113460820, 0, 0, 0, 0, 0,
  444683332165, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517863547990, 580378010710, 654748918870, 0, 0, 0, 0,
  0, 0, 0, 0, 589235373415, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 631672952440, 705824953240, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15473141537, 0, 0, 27190200097, 0, 36344996641,
  39632332577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 27190200099,
  0, 36344996371, 41411834387, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36827210838, 40921965654, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 39504336504, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 977626913, 0, 0, 1699386145, 0,
  2271562273, 2588239649, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1737073171, 0, 2271562275, 2588239651, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2301797462, 2467472470, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2477020792
]⟩

private def group16_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18589827547655, group16_pathWords47, 2, [0, 2, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group16_pathWords47.checked 18589827547655 = true from checked_of_cells (cells := group16_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w592, some w7446, some w11697, some w15630, some w2615, some w13, none, none,
  none, none, some w591, none, none, none, none, some w12, none, none, none, some w25,
  some w19430, some w322, some w4641, some w1732, some w541, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, none, some w416,
  none, some w5911, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w8481, some w1142, some w902, some w7367,
  some w80, some w449, none, none, some w183, none, some w8480, some w1128, some w917, some w7366, some w85, some w204,
  none, none, none, some w158, some w9217, some w18381, some w9248, some w957, some w2079, none, none, none,
  none, none, some w264, some w168, none, some w1520, none, none, none, none, none, none,
  none, some w308, some w1480, some w2755, some w2299, some w15371, none, none, none, none, none, none,
  some w336, some w174, none, some w11544, none, none, none, none, none, none, none, some w385,
  some w167, some w2763, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w11077, none, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2111
]
private def group16_pathWords48 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 371390563105, 434991899185, 517918204465, 580985135665, 654820287025,
  728121033505, 0, 0, 0, 0, 371390563090, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 371924967955, 434991899155, 517918204435,
  580985135635, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 581592814405, 0, 696108157285, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23245308705, 27793179425, 32369885985, 36349559585,
  40926266145, 45507564593, 0, 0, 14049315234, 0, 23245308690, 27793179410, 32369885970,
  36349559570, 40926266130, 45507564594, 0, 0, 0, 18630613539, 22672941587, 28327584275,
  31229321747, 36344996371, 40926267939, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36349550900, 0, 0, 0, 0, 0, 0,
  0, 27793171269, 31837000517, 36349551429, 41373878117, 43541563749, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 43506759830, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43541424519, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1452950305, 0, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309100357
]⟩

private def group16_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18322466030119, group16_pathWords48, 3, [0, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group16_pathWords48.checked 18322466030119 = true from checked_of_cells (cells := group16_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w143, none, none, some w11, none, none,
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
  none, some w87, some w21, some w284, some w282, none, none, none, none, none, none, none,
  some w96, some w23, some w2025, some w1195, none, none, none, none, none, none, none, some w286,
  some w35, some w1389, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6839,
  none, some w149, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7260
]
private def group16_pathWords49 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 508218087985, 0, 0,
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
  0, 27793175109, 32373936709, 36946650981, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390606166, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1168738081, 0, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1733964068
]⟩

private def group16_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001075385111, group16_pathWords49, 3, [0, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group16_pathWords49.checked 19001075385111 = true from checked_of_cells (cells := group16_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w241, some w704, some w120, none, none, some w13409, some w13, none, none,
  none, some w240, none, some w119, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  some w265, some w426, some w428, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w2248, some w2492, some w1601, some w1260, some w2446,
  some w80, some w141, none, none, some w183, some w2247, some w2491, some w1600, some w1259, some w2543, some w85, some w142,
  none, none, none, some w158, some w111, none, none, none, some w1167, none, none, none,
  none, none, some w264, some w168, some w1322, some w1584, some w2603, none, none, none, none, none,
  none, some w752, some w169, some w1218, some w13109, none, none, none, none, none, none, none,
  some w862, some w174, some w9342, none, none, none, none, none, none, none, none, some w1053,
  some w167, none, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w17243,
  some w14533, some w23868, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w14536, some w1841, none, none, none, none,
  none, none, none, none, none, some w5486
]
private def group16_pathWords50 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 299196965665, 361691126305, 444690940705, 0, 0, 654818171425,
  728121033505, 0, 0, 0, 299196965650, 0, 444690940690, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  517981943380, 591129704020, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18699809569, 24319058721, 27793183521, 32374080289, 36949095201,
  40926266145, 45507564321, 0, 0, 14049315234, 18699809554, 24319058706, 27793183506, 32374080274,
  36949095186, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 40926290451, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373871444, 36345356596, 40926290484, 0, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 36945606501, 40926122661, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 40922851926, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1131829793, 1519940385, 1731484193, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1519941172, 1737073204, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073205
]⟩

private def group16_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18863631782695, group16_pathWords50, 3, [0, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group16_pathWords50.checked 18863631782695 = true from checked_of_cells (cells := group16_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w30205, none, some w120, none, none, some w13421, some w13, none, none,
  none, none, none, some w119, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w30654,
  some w1954, some w426, some w1778, some w1191, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w1045, none,
  none, none, none, none, none, none, none, some w81, none, some w325, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w18006, some w25997, some w2248, some w5523, some w2388, some w1260, some w2446,
  some w80, some w19062, none, none, some w183, some w2247, none, some w2495, some w1259, some w2543, some w85, some w204,
  none, none, none, some w158, some w111, none, some w6916, none, some w7961, none, none, none,
  none, none, some w264, some w18307, some w18448, some w1584, some w19003, some w19157, none, none, none, none,
  none, some w308, some w169, some w1218, none, some w9403, none, none, none, none, none, none,
  some w336, some w174, some w7952, some w1356, none, none, none, none, none, none, none, some w385,
  some w2213, some w2028, none, none, none, none, none, none, none, none, some w19001, some w161,
  none, none, none, none, none, none, none, none, none, some w15418, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w17243,
  none, none, none, none, some w6417, some w25300, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w9144, some w25308,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w14787
]
private def group16_pathWords51 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 289748457505, 0, 444690940705, 0, 0, 662103807025,
  728121033505, 0, 0, 0, 0, 0, 444690940690, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 443206376020,
  508326060340, 591129704020, 662875676980, 728031786580, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 662837471350, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10899253041, 14870550561, 18699809569, 22606813729, 27289744161, 32374080289, 36949095201,
  40926266145, 43628516401, 0, 0, 14049315234, 18699809554, 0, 27289744146, 32374080274,
  36949095186, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  31770378771, 0, 41429729811, 0, 0, 0, 0, 0, 23211909684,
  27289723188, 31770378804, 36345356596, 41429729844, 44400386356, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945606501, 0, 45501986661, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41381475414, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 40837006695, 45502121319, 0,
  0, 0, 0, 0, 0, 0, 0, 41429709096, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44400054921, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1131829793, 0, 0, 0,
  0, 2589356833, 2772662305, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2552460884, 2775024180, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2772636297
]⟩

private def group16_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18863635972647, group16_pathWords51, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group16_pathWords51.checked 18863635972647 = true from checked_of_cells (cells := group16_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w24, some w1, some w3, some w78, some w120, none, some w1392, some w423, some w13, none, none,
  none, some w2, none, some w119, none, none, none, some w12, none, none, none, some w25,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w852,
  none, some w172, some w122, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w209, some w14, some w1025, some w1260, some w350,
  some w80, some w141, none, none, some w17, some w51, some w15, some w1043, some w1259, some w360, some w85, some w142,
  none, none, none, some w158, some w111, some w368, some w424, some w1217, some w16, some w92, none, none,
  none, none, some w73, some w3272, some w2021, some w502, some w162, some w365, none, none, none, none,
  none, some w752, some w21, none, none, none, none, none, none, none, none, none,
  some w862, some w23, none, some w10309, none, none, none, none, none, none, none, some w1053,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w1129, some w37,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2063, none, some w1385, none, none,
  none, some w5795, none, none, none, none, none, some w1684, none, none, none, some w3139,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17745
]
private def group16_pathWords52 : PathTable 10 := ⟨#[
  0, 182946518065, 251665994785, 298089816865, 371390559265, 444690940705, 0, 581525189665, 654820652065,
  728121033505, 0, 0, 0, 298089816850, 0, 444690940690, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690936100,
  0, 581525188900, 654820651300, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630613537, 23211909921, 27792851745, 32374080289, 36345324321,
  40926266145, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27792851730, 32374080274,
  36345324306, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 27792851475,
  32374080019, 36345324051, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27792847140, 32374075684, 36345360676, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793170741, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36946650198, 0, 43506833526, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413347, 0,
  1737073171, 0, 0, 0, 2844222787, 0, 0, 0, 0,
  0, 1704603940, 0, 0, 0, 2844222772, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2721421430
]⟩

private def group16_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19142804521783, group16_pathWords52, 3, [2, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group16_pathWords52.checked 19142804521783 = true from checked_of_cells (cells := group16_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w592, some w120, some w15603, some w358, some w4427, some w13, none, none,
  none, some w2, some w591, some w119, some w15602, some w357, some w4426, some w12, none, none, none, none,
  some w195, some w63, some w19584, some w219, some w2462, some w0, none, none, none, none, some w7, none,
  some w513, none, some w122, none, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w1142, some w902, some w5268,
  some w80, some w41, none, none, some w17, some w51, some w15, some w1128, some w917, some w5267, some w85, some w204,
  none, none, none, none, some w1024, some w554, some w297, some w3840, some w16, some w92, none, none,
  none, none, some w73, some w22, some w9270, some w502, some w1325, none, none, none, none, none,
  none, some w87, some w532, some w1188, none, none, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1747, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w24045, some w1223,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3958
]
private def group16_pathWords53 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390563105, 444690940705, 517918573345, 581593023265, 654820655905,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 444690940690, 517918573330, 581593023250,
  654820655890, 728121033490, 0, 0, 0, 0, 371390562835, 444690940435, 517918573075,
  581593022995, 654820655635, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517918568740, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27793179425, 32369885985, 36345365281,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793179410, 32369885970,
  36345365266, 40926266130, 45507564594, 0, 0, 0, 0, 23211910179, 27793179155,
  32369885715, 36345365011, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32369910564, 36345360676, 40926290724, 0, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793082759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1985626643, 2271560211, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309178727
]⟩

private def group16_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19559416349239, group16_pathWords53, 3, [2, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group16_pathWords53.checked 19559416349239 = true from checked_of_cells (cells := group16_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w592, some w120, some w15603, some w358, some w4427, some w13, none, none,
  none, some w2, some w591, some w119, some w15602, some w357, some w4426, some w12, none, none, none, some w25,
  none, none, some w4641, none, some w541, none, none, none, none, none, some w77, none,
  some w1509, none, some w428, none, none, none, none, none, none, some w66, none, some w416,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w14, some w1142, some w902, some w5268,
  some w80, some w449, none, none, some w183, some w51, some w15, some w1128, some w917, some w5267, some w85, some w204,
  none, none, none, some w158, some w111, none, some w7892, some w957, some w1167, none, none, none,
  none, none, some w264, some w168, some w12943, some w1584, some w2603, none, none, none, none, none,
  none, some w308, some w1480, some w2755, none, none, none, none, none, none, none, none,
  some w336, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, some w2763, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w24046, some w1021, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3958
]
private def group16_pathWords54 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390563105, 444690940705, 517918573345, 581593023265, 654820655905,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 444690940690, 517918573330, 581593023250,
  654820655890, 728121033490, 0, 0, 0, 298089816595, 0, 0, 517918204435,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  517918564660, 0, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 581592814405, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211909921, 27793179425, 32369885985, 36345365281,
  40926266145, 45507564593, 0, 0, 14049315234, 18630613554, 23211909906, 27793179410, 32369885970,
  36345365266, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  32369910291, 36344996371, 40926290451, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32369910324, 36345356596, 40926290484, 0, 0, 0, 0, 0,
  0, 27793171269, 31837000517, 36349551429, 0, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43541424519, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1985626898, 2271560466, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309178727
]⟩

private def group16_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19696855302695, group16_pathWords54, 3, [1, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group16_pathWords54.checked 19696855302695 = true from checked_of_cells (cells := group16_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w989, some w713, none, some w11739, some w13, none, none,
  none, some w2, none, none, some w712, none, none, some w12, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, some w109,
  some w13356, none, some w1801, some w1113, none, none, none, none, none, some w4, some w1456, none,
  some w263, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w448, some w15128, some w1287,
  some w80, some w3073, none, none, some w17, some w51, some w15, some w1763, some w2335, some w1314, some w85, some w204,
  none, none, none, some w522, none, none, some w3280, some w512, some w16, some w176, none, none,
  none, none, some w73, some w22, some w2022, some w13053, some w639, some w165, none, none, none, none,
  none, some w146, some w7896, some w2447, some w2215, some w897, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724, none, none, none, some w1442, some w1051,
  none, none, none, none, none, none, none, none, some w10039, some w4326, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2284
]
private def group16_pathWords55 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690810145, 517986403105, 0, 654825440545,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 517986403090, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517986394420, 0, 654825427540, 728121024820, 0, 0, 0, 0, 0,
  444690797125, 517986259525, 0, 654825427525, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27793175585, 32374141985, 36950065953,
  40926266145, 45507556385, 0, 0, 15729124674, 18630613554, 23211909906, 27793175634, 32374150194,
  36950065938, 40926266130, 45507564594, 0, 0, 0, 17807411619, 0, 0,
  32374149651, 36950065683, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32374141220, 36950057268, 40926589220, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32374141221, 36949922373, 40926589221, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372, 0, 0, 0, 2557882660, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 2557882661, 2844222245, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737137545
]⟩

private def group16_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582232759, group16_pathWords55, 3, [3, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group16_pathWords55.checked 20100582232759 = true from checked_of_cells (cells := group16_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w529, some w390, none, some w6571, some w11, none, none,
  some w26, some w2, some w285, some w600, some w977, none, some w8062, some w50, none, none, none, some w476,
  none, none, some w205, none, none, some w0, none, none, none, none, some w27, some w109,
  some w7464, none, some w1801, some w580, none, none, none, none, none, some w2997, none, none,
  some w19769, none, none, none, none, none, none, none, some w3307, none, none, none,
  none, none, none, none, none, none, none, some w3309, none, none, none, none,
  none, none, none, none, none, none, some w3321, none, none, none, none, none,
  none, none, none, none, none, some w3326, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w1249, some w749, some w1523,
  some w79, some w41, none, none, some w17, some w51, some w15, some w1035, some w1445, some w2341, some w124, some w88,
  none, none, none, some w522, none, none, some w3280, some w512, some w16, some w176, none, none,
  none, none, some w201, some w82, some w10195, some w15245, some w1315, some w920, none, none, none, none,
  none, some w146, some w5261, some w18637, some w2215, none, none, none, none, none, none, none,
  some w159, some w5836, none, none, none, none, none, none, none, none, none, some w200,
  some w6499, none, none, none, none, none, none, none, none, none, some w234, some w6956,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, none,
  none, none, some w2870, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w8433
]
private def group16_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690801985, 517986402865, 0, 654825432385,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 444690797650, 517986402610, 0,
  654825428050, 728121033010, 0, 0, 0, 279800416675, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 444690797140,
  517986394900, 0, 654825427540, 728121025300, 0, 0, 0, 0, 0,
  444690797605, 0, 0, 654825428005, 0, 0, 0, 0, 0,
  0, 0, 517982995030, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146526055, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662251394680, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700417664905,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27793175105, 32374150177, 36950065713,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793174850, 32374150162,
  36950065458, 40926265650, 45507564562, 0, 0, 0, 17807411619, 0, 0,
  32374149651, 36950065683, 40926265875, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 32374149652, 36950057748, 40926589460, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373937189, 36350137381, 40926589221, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946657878, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390712167, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43776104056,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 0,
  0, 0, 2557911826, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557911845
]⟩

private def group16_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582228639, group16_pathWords56, 3, [1, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group16_pathWords56.checked 20100582228639 = true from checked_of_cells (cells := group16_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w713, none, none, some w13, none, none,
  some w26, some w2, some w824, some w477, some w712, none, some w9476, some w12, none, none, none, none,
  none, none, some w1038, none, none, some w56, none, none, none, none, some w27, none,
  some w7465, none, none, some w397, none, none, none, none, none, some w31, some w8043, none,
  some w834, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w2252, some w2293, some w1287,
  some w80, some w141, none, none, none, some w51, some w15, some w1845, some w2292, some w1314, some w85, some w142,
  none, none, none, none, none, none, some w1446, some w1946, some w123, some w93, none, none,
  none, none, some w201, some w82, some w8526, some w13054, some w684, some w546, none, none, none, none,
  none, some w239, some w86, some w8560, some w564, some w1274, none, none, none, none, none, none,
  some w232, some w90, none, none, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, none,
  none, none, some w3812, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w11170, some w4131, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group16_pathWords57 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517986403105, 0, 0,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 444690813970, 517986403090, 0,
  654825444370, 728121033490, 0, 0, 0, 0, 0, 0, 517986402595,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517986398740, 0, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 517986263365, 0, 654825431365, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27793175873, 32374149921, 36950065953,
  40926266145, 45507564321, 0, 0, 0, 18630613554, 23211909906, 27793175570, 32374149906,
  36950065938, 40926266130, 45507564306, 0, 0, 0, 0, 0, 0,
  32374150163, 36950065443, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32374141460, 36950061588, 40926261780, 45507555860, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36949926213, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 0,
  0, 0, 2590327570, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2590187845, 2844222277, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group16_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582232879, group16_pathWords57, 3, [1, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group16_pathWords57.checked 20100582232879 = true from checked_of_cells (cells := group16_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w884, some w59, none, some w9475, some w11, none, none,
  none, some w2, none, some w661, some w19600, none, some w7486, some w2929, none, none, none, some w1360,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, some w344,
  some w2910, none, some w4035, some w667, none, none, none, none, none, some w4, some w1456, none,
  some w263, some w18, none, none, none, none, none, none, some w1955, none, none, none,
  none, none, none, none, none, none, none, some w1957, none, none, none, none,
  none, none, none, none, none, none, some w1958, none, none, none, none, none,
  none, none, none, none, none, some w1959, none, none, none, none, none, none,
  none, none, none, none, none, some w971, none, some w1310, some w14, none, some w749, some w188,
  some w79, some w41, none, none, some w436, some w51, some w15, none, some w3836, some w18756, some w7943, some w1132,
  none, none, none, none, some w2073, none, some w11392, some w512, some w16, some w1251, none, none,
  none, none, some w73, some w22, some w2022, some w6933, some w639, some w165, none, none, none, none,
  none, some w400, some w18514, some w2447, some w4808, some w2766, none, none, none, none, none, none,
  some w479, some w3995, none, none, none, none, none, none, none, none, none, some w662,
  some w4815, none, none, none, none, none, none, none, none, none, some w711, some w4010,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1410, none, none, none, some w1759, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w11157, some w6086, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group16_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690801745, 517983327265, 0, 654825432145,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 517986260290, 0,
  654825428290, 728120890690, 0, 0, 0, 296661518755, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  517983326500, 0, 654825431380, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 517986259525, 0, 654825427525, 728120889925, 0, 0, 0, 0,
  0, 0, 517982999590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146599015, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662252562040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700436342665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 0, 17825307185, 23211909921, 0, 32374150177, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 0, 32373957906,
  36949923138, 40926123330, 45507563826, 0, 0, 0, 0, 21783611811, 0,
  32374149411, 36950065683, 40926265875, 45507563811, 0, 0, 0, 0, 23211909924,
  27793174820, 32374141220, 36946989348, 40926589220, 45507555620, 0, 0, 0, 0,
  0, 27793175061, 32374141461, 36949922373, 40926589461, 45507555861, 0, 0, 0,
  0, 0, 0, 32373940566, 36946662438, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41390785127, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43777271416,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450744369, 0, 0,
  0, 2557911841, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557882901, 2844221973, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group16_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582234711, group16_pathWords58, 3, [0, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group16_pathWords58.checked 20100582234711 = true from checked_of_cells (cells := group16_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w100, some w19603, none, some w2224, some w2624, none, none,
  none, some w2, some w136, none, some w19602, none, none, some w2623, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  some w1985, none, none, some w67, none, none, none, none, none, some w4, some w19601, none,
  some w263, some w3012, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, none, some w2293, some w18759,
  some w5032, some w141, none, none, some w17, some w359, some w15, some w373, some w2292, some w18758, some w4807, some w142,
  none, none, none, none, none, none, some w4155, some w512, some w16, some w445, none, none,
  none, none, some w73, some w22, some w5009, some w3407, some w162, some w365, none, none, none, none,
  none, some w87, some w18515, some w18757, some w5031, some w4388, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3257, some w829, none,
  some w24158, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w9100, none, some w515, none, none, none,
  none, none, none, none, none, none, some w2066
]
private def group16_pathWords59 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 444690813985, 517986341665, 0, 654825444385,
  728120972065, 0, 0, 0, 298089816850, 362514326290, 0, 517986341650, 0,
  0, 728120972050, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517986398500, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 517986328885, 0, 654825427525, 728120959285, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 0, 32374149921, 36950004513,
  40926204705, 45507564321, 0, 0, 15729124674, 18916942610, 23211909906, 27793175874, 32374149906,
  36950004498, 40926204690, 45507564306, 0, 0, 0, 0, 0, 0,
  32374145555, 36950065683, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 32374149924, 36950061348, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32374145589, 36949991733, 40926191925, 45507559989, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1182308914, 1450744370, 0,
  2023384370, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1403619172, 0, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990398533
]⟩

private def group16_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582236951, group16_pathWords59, 3, [1, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group16_pathWords59.checked 20100582236951 = true from checked_of_cells (cells := group16_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w11628, none, some w3, some w137, none, some w15606, none, none, none, none, none,
  some w7438, some w2, some w136, none, some w31178, none, none, some w8095, none, none, none, some w1360,
  none, none, some w31177, none, none, some w10483, none, none, none, none, some w15519, some w344,
  some w31173, none, some w4035, some w5382, none, none, none, none, none, none, some w1244, none,
  none, none, none, none, none, none, none, none, some w4200, none, none, none,
  none, none, none, none, none, none, none, some w4648, none, none, none, none,
  none, none, none, none, none, none, some w4653, none, none, none, none, none,
  none, none, none, none, none, some w4657, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w14895, some w340, some w14, none, some w8521, some w28084,
  none, none, none, none, some w436, some w359, some w15, none, some w27422, some w28181, some w15303, some w8644,
  none, none, none, none, some w2073, none, some w27423, some w28180, some w15302, some w13264, none, none,
  none, none, some w26339, some w11334, some w895, some w11421, some w11484, some w15505, none, none, none, none,
  none, some w400, some w15127, some w2813, some w4808, some w2304, none, none, none, none, none, none,
  some w27392, some w9314, none, none, none, none, none, none, none, none, none, some w28063,
  some w8583, none, none, none, none, none, none, none, none, none, some w28704, some w9380,
  none, none, none, none, none, none, none, none, none, some w19076, none, none,
  none, none, none, none, none, none, none, none, none, some w3051, none, some w6386,
  none, none, some w24153, none, none, none, none, none, none, some w3257, none, none,
  some w24155, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w24066
]
private def group16_pathWords60 : PathTable 10 := ⟨#[
  0, 153168077905, 0, 298089816865, 362514326305, 0, 517983069265, 0, 0,
  0, 0, 0, 251665990930, 298089816850, 362514326290, 0, 517986341170, 0,
  0, 728120971570, 0, 0, 0, 296661518755, 0, 0, 517986341155,
  0, 0, 728120971555, 0, 0, 0, 0, 348490663780, 444690800980,
  517986201940, 0, 654825431380, 728120832340, 0, 0, 0, 0, 0,
  0, 517982987845, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983049030, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147390055, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265218680, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700638848905,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 15729124433, 18916942625, 23211909921, 0, 32373941841, 36946732113,
  0, 0, 0, 0, 15729124626, 18916942610, 23211909906, 0, 32374146322,
  36950004018, 40926204210, 45507560722, 0, 0, 0, 0, 21783611811, 0,
  32374146323, 36950004003, 40926204195, 45507560723, 0, 0, 0, 0, 21804713828,
  27793174868, 32373940564, 36350140756, 40926064980, 45507551572, 0, 0, 0, 0,
  0, 27793175061, 32374137621, 36946650693, 40926589461, 45507552021, 0, 0, 0,
  0, 0, 0, 32373937478, 36946711878, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946662503, 41391576167, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390786168, 43789928056,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43777288073, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 645438001, 0, 1182308913, 0, 0, 2023383601,
  0, 0, 0, 0, 0, 0, 1182308914, 0, 0,
  2023384338, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1990402388
]⟩

private def group16_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582238791, group16_pathWords60, 3, [0, 1, 3, 6]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group16_pathWords60.checked 20100582238791 = true from checked_of_cells (cells := group16_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w8682, some w390, some w10438, some w31842, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w30222,
  none, some w8681, some w205, some w9467, none, some w0, none, none, none, none, some w7, some w155,
  none, none, some w9473, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, some w185, some w9472, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w414, none, none, some w302, some w749, some w11455,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w12893, some w27133, some w512, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w286,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14466, none,
  none, some w149, some w23989, some w12566, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17352, some w17440, some w1223,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w14569, some w1140, none, none, none, none, none, none,
  none, none, none, some w5216
]
private def group16_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 457824354865, 517986402865, 591203222065, 653444737585,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298343563795, 0, 457824354835, 517986402835,
  591203222035, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 654804922660, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 654802293670, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729120289, 0, 0, 27238441761, 32374150177, 36950201377,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 28614022179,
  31518720531, 36950065683, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 979850273, 0, 0, 1737073441, 1969920033,
  2270602017, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1698859427, 1990820371, 2271560211, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 1967264678, 2309170262, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309170263
]⟩

private def group16_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100586947095, group16_pathWords61, 2, [0, 2, 5, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group16_pathWords61.checked 20100586947095 = true from checked_of_cells (cells := group16_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells62 : List (Option (WordWitness 10)) := [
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
  none, none, some w17437, some w17584, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, some w1476, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17537
]
private def group16_pathWords62 : PathTable 10 := ⟨#[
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
  2309378849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 2271555876, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2300654951
]⟩

private def group16_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20101119099671, group16_pathWords62, 3, [0, 3, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group16_pathWords62.checked 20101119099671 = true from checked_of_cells (cells := group16_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group16_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w30081, some w1, some w30260, some w3553, some w8682, some w3432, some w31533, none, some w11, none, none,
  none, some w30259, some w3552, none, some w3431, some w31532, none, none, none, none, none, none,
  none, some w8681, some w205, some w9467, none, some w0, none, none, none, none, some w7, some w155,
  none, none, some w9473, none, none, none, none, none, none, some w4, some w4639, some w31525,
  some w263, some w178, none, none, none, none, none, none, some w5, some w185, some w9472, some w2230,
  none, none, none, none, none, none, none, some w31524, none, none, none, none,
  none, none, none, none, none, none, some w31788, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w414, none, none, some w2972, some w320, some w5274,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2595, some w27132, some w512, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w286,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14466, none,
  none, some w1917, some w11098, some w12566, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12523, some w24073, some w1223,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w14569, some w1140, none, none, none, none, none, none,
  none, none, none, some w5216
]
private def group16_pathWords63 : PathTable 10 := ⟨#[
  0, 157176654385, 251665994785, 315803214625, 363335164705, 457824354865, 517884781345, 589575922465, 0,
  728121033265, 0, 0, 0, 315803214610, 363335164690, 0, 517884781330, 589575922450,
  0, 0, 0, 0, 0, 0, 0, 457824354835, 517986402835,
  591203222035, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 654804922660, 0, 0, 0, 0, 0, 0,
  444690797125, 517881281125, 589519103605, 654825427525, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 654802293670, 700386477910, 0, 0, 0,
  0, 0, 0, 0, 589519103575, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 636212635000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729120289, 0, 0, 27737563937, 31764095777, 36848444193,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 27238416915,
  31518704147, 36950065683, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 979850273, 0, 0, 1699324705, 1967760161,
  2270602017, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1737048595, 1990803987, 2271560211, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 1967264678, 2309170262, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309170263
]⟩

private def group16_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20102730236439, group16_pathWords63, 2, [0, 2, 5, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group16_pathWords63.checked 20102730236439 = true from checked_of_cells (cells := group16_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch96 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group16_seed0, group16_seed1, group16_seed2, group16_seed3, group16_seed4, group16_seed5, group16_seed6, group16_seed7, group16_seed8, group16_seed9, group16_seed10, group16_seed11, group16_seed12, group16_seed13, group16_seed14, group16_seed15, group16_seed16, group16_seed17, group16_seed18, group16_seed19, group16_seed20, group16_seed21, group16_seed22, group16_seed23, group16_seed24, group16_seed25, group16_seed26, group16_seed27, group16_seed28, group16_seed29, group16_seed30, group16_seed31, group16_seed32, group16_seed33, group16_seed34, group16_seed35, group16_seed36, group16_seed37, group16_seed38, group16_seed39, group16_seed40, group16_seed41, group16_seed42, group16_seed43, group16_seed44, group16_seed45, group16_seed46, group16_seed47, group16_seed48, group16_seed49, group16_seed50, group16_seed51, group16_seed52, group16_seed53, group16_seed54, group16_seed55, group16_seed56, group16_seed57, group16_seed58, group16_seed59, group16_seed60, group16_seed61, group16_seed62, group16_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end
