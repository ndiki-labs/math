module
import all RamseyC11.EightEdgeEars.Part01
import all RamseyC11.CliqueEarChecking

import all RamseyC11.EightEdgeEars.Part03Segment010


section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group21_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w1363, some w1592, some w38, some w847, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, none, some w215, some w419, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w2747, some w11353, some w11411,
  some w1298, some w283, none, none, some w17, some w121, some w15, none, none, none, some w267, some w1852,
  none, none, none, some w158, some w111, none, some w2671, some w2170, some w16, some w176, none, none,
  none, none, some w156, some w22, some w352, none, some w1555, some w6965, none, none, none, none,
  none, some w146, some w21, none, some w1160, some w1110, none, none, none, none, none, none,
  some w159, some w23, none, some w192, none, none, none, none, none, none, none, some w200,
  some w170, some w1184, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w9373, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w751, some w193, some w3964, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6066, some w1581, none, none, none, none, none, none, none, none,
  none, some w25020
]
private def group21_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508218218545, 581519452465, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 661982312020, 696113460820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181881393, 31762061361, 36344867121,
  39601984545, 43896951841, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  0, 41398265154, 45424796994, 0, 0, 0, 18630613539, 23211909651, 0,
  31763638659, 36344965779, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 32373936724, 0, 41398265124, 45424796964, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41373894501, 43507091301, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40853718375, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43559319609, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560241, 2557891617, 2743559457, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2467452536,
  2735887992, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2723575865
]⟩

private def group21_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040080056983, group21_pathWords0, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group21_pathWords0.checked 18040080056983 = true from checked_of_cells (cells := group21_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w1363, some w1592, some w38, some w847, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w490,
  none, none, some w215, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w150, some w116, some w14, some w1464, some w281, some w7909,
  some w1298, some w141, none, none, some w17, some w121, some w15, some w373, none, none, some w267, some w142,
  none, none, none, some w158, some w111, some w2597, some w2671, some w2170, some w16, some w92, none, none,
  none, none, some w156, some w22, some w9251, some w8533, some w162, some w365, none, none, none, none,
  none, some w752, some w21, none, some w1160, some w1110, none, none, none, none, none, none,
  some w862, some w23, some w11507, some w192, none, none, none, none, none, none, none, some w1053,
  some w170, some w187, none, none, none, none, none, none, none, none, some w1129, some w37,
  none, none, none, none, none, none, none, none, none, some w9373, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, none, some w2070, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6865
]
private def group21_pathWords1 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 508218218545, 581519452465, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690731860,
  0, 0, 661982312020, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 15442793505, 18630611745, 23211909921, 27792725025, 32373953569, 36344928801,
  39601984545, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 0,
  0, 41398265154, 45507564306, 0, 0, 0, 18630613539, 23211909651, 27793171539,
  31763638659, 36344965779, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 31762979364, 36344928804, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793170741, 32373936709, 0, 41373894501, 43507091301, 0, 0, 0,
  0, 0, 0, 32373871446, 36946650198, 41377151094, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43559319609, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 0, 2843956257, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2721609300
]⟩

private def group21_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040080057111, group21_pathWords1, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group21_pathWords1.checked 18040080057111 = true from checked_of_cells (cells := group21_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, none, some w853, some w807, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  none, none, some w215, some w419, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w116, some w14, some w1761, some w1901, some w526,
  some w80, some w141, none, none, some w183, some w121, some w15, none, some w1871, some w1573, some w85, some w142,
  none, none, none, some w158, some w111, none, none, none, none, none, none, none,
  none, none, some w264, some w168, some w1322, none, some w1587, some w1130, none, none, none, none,
  none, some w752, some w169, none, some w1160, some w1110, none, none, none, none, none, none,
  some w862, some w174, none, none, none, none, none, none, none, none, none, some w1053,
  some w167, none, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w772, some w2437, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w3133, some w3139,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w7283
]
private def group21_pathWords2 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 0, 508219136545, 581519514145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  0, 0, 661982312020, 696113460820, 0, 0, 0, 0, 0,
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
  27793170740, 32373871444, 0, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 0, 41373894501, 43507091301, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891361, 2844222769, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2587391572, 2844222772, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2721408905
]⟩

private def group21_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040080057127, group21_pathWords2, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group21_pathWords2.checked 18040080057127 = true from checked_of_cells (cells := group21_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w1363, some w1592, some w38, some w847, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, some w215, some w419, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w2747, some w3979, some w1375,
  some w1298, some w283, none, none, some w17, some w121, some w15, none, none, none, some w267, some w1852,
  none, none, none, some w158, some w111, none, some w2671, some w2170, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1481, some w266, some w1587, some w2220, none, none, none, none,
  none, some w191, some w21, none, some w1577, some w6527, none, none, none, none, none, none,
  some w222, some w23, none, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w9373, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w751, some w193, some w10084, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1966, some w2739, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group21_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 508218218545, 581519452465, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 661982312020, 696113460820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181881393, 31763638577, 36344965681,
  39601984545, 43896951841, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  0, 41398265154, 45424796994, 0, 0, 0, 18630613539, 23211909651, 0,
  31763638659, 36344965779, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32366470740, 36946650708, 41376314964, 45503030868, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 41398264389, 45424796229, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43559319609, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560241, 2557891617, 2839049761, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586912376,
  2838570616, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group21_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040080058903, group21_pathWords3, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group21_pathWords3.checked 18040080058903 = true from checked_of_cells (cells := group21_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w823, none, some w431, some w807, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w72, none, some w215, some w419, none, none, none, none, none, some w66, none, none,
  none, some w154, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w14, some w1761, some w5819, some w1286,
  some w80, some w8634, none, none, some w183, some w121, some w15, none, some w1387, some w1573, some w85, some w204,
  none, none, none, some w158, some w111, none, some w2290, none, none, none, none, none,
  none, none, some w264, some w168, some w1481, some w266, some w1587, some w1196, none, none, none, none,
  none, some w308, some w169, some w7903, some w1182, some w2128, none, none, none, none, none, none,
  some w336, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, some w7412, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  some w1106, none, none, none, none, some w6877, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w11069, none, none, none, none, some w2875,
  none, none, none, none, none, none, none, none, none, some w17755
]
private def group21_pathWords4 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361760323105, 0, 517983196705, 581519514145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517982987860, 0, 661982312020, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 23211909921, 27182799393, 32366679585, 36946859553,
  40926266145, 45503239713, 0, 0, 14049315234, 18630611730, 23211909906, 0, 32373949794,
  36344969634, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  32373892419, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32366470740, 36946650708, 41376314964, 45507551540, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36342240069, 40926057285, 45507552069, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43592726919, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 1450742561, 0, 0,
  0, 0, 2838779425, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1445632052, 0, 0, 0, 0, 2844222004, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2724692805
]⟩

private def group21_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040080058919, group21_pathWords4, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group21_pathWords4.checked 18040080058919 = true from checked_of_cells (cells := group21_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w974, none, some w59, some w1592, some w38, some w847, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w265, none, some w215, some w419, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w2747, some w1313, some w188,
  some w1298, some w1404, none, none, some w17, some w121, some w15, none, some w254, none, some w267, some w1852,
  none, none, none, some w158, some w111, none, some w2674, some w2170, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1374, some w1143, some w1587, some w165, none, none, none, none,
  none, some w191, some w21, some w9287, some w160, some w475, none, none, none, none, none, none,
  some w222, some w23, none, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w9373, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7269, some w2528, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17694, some w427, none, none, none, none, none, none, none, none,
  none, some w8439
]
private def group21_pathWords5 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361491887665, 0, 517983327265, 581519452465, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517981943380, 0, 661982312020, 696113460820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181881393, 32366810145, 36946990113,
  39601984545, 45503370273, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32373957954,
  0, 41398265154, 45424796994, 0, 0, 0, 18630613539, 23211909651, 0,
  32373884259, 36344965779, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32373880404, 36945606228, 41376314964, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36343226949, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43559319609, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2302039073, 2553697313, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586072632,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2722456457
]⟩

private def group21_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040080060951, group21_pathWords5, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group21_pathWords5.checked 18040080060951 = true from checked_of_cells (cells := group21_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, some w1363, some w1592, some w38, some w847, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, some w215, some w814, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w2747, some w3979, some w1375,
  some w1298, some w283, none, none, some w17, some w121, some w15, none, none, none, some w267, some w1852,
  none, none, none, some w158, some w111, some w277, some w2671, some w2170, some w16, some w92, none, none,
  none, none, some w156, some w22, none, some w1285, some w1766, some w1526, none, none, none, none,
  none, some w191, some w21, some w284, some w1160, some w2127, none, none, none, none, none, none,
  some w222, some w23, some w1423, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w9373, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, some w751, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w9130, some w6859, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1991
]
private def group21_pathWords6 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 508218218545, 581519452465, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 661982312020, 728048498260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181881393, 31763638577, 36344965681,
  39601984545, 43896951841, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  0, 41398265154, 45424796994, 0, 0, 0, 18630613539, 23211909651, 27181681059,
  31763638659, 36344965779, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36827199060, 40853730900, 45417133652, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650981, 41373894501, 45503031141, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41398248534, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43559319609, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  2271560241, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2199025236, 2467460692, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2468632184
]⟩

private def group21_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040080122391, group21_pathWords6, 3, [0, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group21_pathWords6.checked 18040080122391 = true from checked_of_cells (cells := group21_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w797, some w853, some w721, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  none, some w97, some w215, some w814, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, some w758,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w14, some w6902, some w1901, some w6136,
  some w80, some w7987, none, none, some w183, some w121, some w15, some w1550, some w1871, some w1199, some w85, some w204,
  none, none, none, some w158, some w111, none, none, some w2150, none, none, none, none,
  none, none, some w264, some w168, none, some w1285, some w1766, some w1526, none, none, none, none,
  none, some w308, some w169, some w284, some w1160, some w1100, none, none, none, none, none, none,
  some w336, some w174, some w1175, some w1875, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w5848, some w161,
  none, none, none, none, none, none, none, none, none, some w6167, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, some w250, some w11143, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w9130, some w6859, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1868
]
private def group21_pathWords7 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 18630611745, 23211909921, 27182860065, 31763700257, 36830537505,
  40926266145, 45420472097, 0, 0, 14049315234, 18630611730, 23211909906, 27182930034, 31763696034,
  36946859634, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 36946011459, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36827199060, 40853730900, 45417133652, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36946650981, 41373894501, 45507285829, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40921805910, 45507294294, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41380369464, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43610620809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  2271560481, 2470799137, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2199025236, 2467460692, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587121272
]⟩

private def group21_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040080122407, group21_pathWords7, 3, [0, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group21_pathWords7.checked 18040080122407 = true from checked_of_cells (cells := group21_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w3556, some w84, some w853, some w807, some w110, some w13, none, none,
  none, some w2, none, some w83, none, none, none, some w12, none, none, none, some w25,
  none, some w322, none, none, none, none, none, none, none, none, some w77, none,
  none, none, some w215, some w419, none, none, none, none, none, some w66, none, some w967,
  none, none, none, none, none, none, none, none, some w74, none, some w898, some w4039,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w202, some w1216, some w1901, some w526,
  some w80, some w449, none, none, some w183, some w121, some w203, some w1232, some w1871, some w1573, some w85, some w204,
  none, none, none, some w158, some w1120, some w1789, none, none, none, none, none, none,
  none, none, some w264, some w168, none, none, some w1587, some w1130, none, none, none, none,
  none, some w308, some w169, some w3282, some w6152, some w6163, none, none, none, none, none, none,
  some w336, some w174, some w7951, some w7964, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1703, none, none, some w6409, some w1944, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1670, some w17749, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w9154
]
private def group21_pathWords8 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371317053985, 434991899425, 508219136545, 581519514145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 661982312020, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 591129692005, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982311510, 696113460310, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 22675039009, 27186991905, 31763700257, 36344969761,
  40926266145, 45507564593, 0, 0, 14049315234, 18630611730, 22675038994, 27186991890, 31763696034,
  36344969634, 40926266130, 45507564594, 0, 0, 0, 18630613539, 22675038739, 27186993699,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 0, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945741669, 41373894469, 43507091269, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41376314454, 43507020886, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699185441, 0,
  0, 2557753889, 2844214049, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2585867350, 2721608790, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719172489
]⟩

private def group21_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040080319015, group21_pathWords8, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group21_pathWords8.checked 18040080319015 = true from checked_of_cells (cells := group21_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w13329, some w1363, some w1592, some w38, some w847, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, some w215, some w419, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w1474,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w302, some w11347, some w11405,
  none, some w283, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w222, some w23, none, some w192, none, none, none, none, none, none, none, some w286,
  none, some w1486, none, none, none, none, none, none, none, none, none, some w1771,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2425, some w23981, some w751, none, some w2487, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2657, some w1942, none, some w926, none, none, none, none,
  none, none, none, some w7795, none, some w8448, none, none, none, none, none, none,
  none, none, none, some w2018
]
private def group21_pathWords9 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 443793709105, 508218218545, 581519452465, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 661982312020, 696113460820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728048485750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 27238441761, 31476848689, 36327041329,
  0, 43896951841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 0, 45503030359, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45417121144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1702400801, 1967302961,
  2271560241, 0, 2743555105, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2016486486, 2301699158, 0, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 2301699159, 0, 2838570071,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883640
]⟩

private def group21_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040080581143, group21_pathWords9, 2, [0, 5, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group21_pathWords9.checked 18040080581143 = true from checked_of_cells (cells := group21_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w8019, some w853, some w807, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w1162,
  none, none, some w215, some w419, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1245, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w1899, some w116, some w14, some w302, some w1901, some w526,
  some w80, some w973, none, none, some w183, some w121, some w15, some w303, some w1871, some w1573, some w85, some w993,
  none, none, none, some w1052, some w111, some w1121, none, none, none, none, none, none,
  none, none, some w1599, some w168, none, none, some w1587, some w1130, none, none, none, none,
  none, some w308, some w169, none, some w1160, some w1110, none, none, none, none, none, none,
  some w336, some w174, some w7950, some w5854, none, none, none, none, none, none, none, some w1521,
  some w167, none, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1822, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2425, some w3130, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4750, some w3957, none, none, none, none, none, none,
  none, none, none, some w12585
]
private def group21_pathWords10 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 443794627105, 508219136545, 581519514145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 0, 661982312020, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 14050433569, 18630611745, 23211909921, 27238441761, 31763700257, 36344969761,
  40926266145, 45507494689, 0, 0, 14049315234, 18630611730, 23211909906, 27238441746, 31763696034,
  36344969634, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  0, 0, 0, 0, 0, 0, 0, 0, 23498203444,
  27793170740, 0, 0, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 41373894501, 43507091301, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373894486, 43507091286, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1702400801, 1985231393,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371862, 2309108822, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309108823
]⟩

private def group21_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040080581159, group21_pathWords10, 3, [0, 5, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group21_pathWords10.checked 18040080581159 = true from checked_of_cells (cells := group21_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w9419, none, some w8029, some w807, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, some w921, none, none, some w0, none, none, none, none, some w77, none,
  none, none, none, some w419, none, none, none, none, none, some w66, none, none,
  some w1910, some w1425, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w5366, none, none,
  none, none, none, none, none, none, some w94, some w89, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w12824, some w12871, some w1108, none,
  some w80, some w41, none, none, some w183, some w121, some w18204, none, some w1157, some w1573, some w85, some w204,
  none, none, none, some w158, some w111, some w1373, some w2020, some w2170, some w16, some w92, none, none,
  none, none, some w156, some w168, none, none, none, some w1036, none, none, none, none,
  none, some w191, some w169, none, some w3065, some w19223, none, none, none, none, none, none,
  some w222, some w174, some w3678, some w7410, none, none, none, none, none, none, none, some w272,
  some w167, some w187, none, none, none, none, none, none, none, none, some w347, some w8620,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w24023, none,
  none, some w5795, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w12703
]
private def group21_pathWords11 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 371384883745, 0, 508224447025, 581519514145, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 508224446995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 661982054245, 726673950565, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696113448295, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211881505, 27787500065, 31764026145, 0,
  40926266145, 45507564577, 0, 0, 14049315234, 18630611730, 23211555234, 0, 31764026130,
  36344969634, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27188109843,
  31764027939, 36344965779, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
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
  0, 1985227411, 0, 0, 2844222787, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2838644071
]⟩

private def group21_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17765210538551, group21_pathWords11, 3, [2, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group21_pathWords11.checked 17765210538551 = true from checked_of_cells (cells := group21_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w9419, none, some w8029, some w807, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  some w744, none, some w921, none, none, none, none, none, none, none, some w77, none,
  none, none, none, some w419, none, none, none, none, none, some w66, some w1405, none,
  some w1910, some w5089, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w5366, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2071, some w2439, some w116, some w1319, some w12871, some w1108, some w27750,
  some w80, some w1275, none, none, some w183, some w121, some w1412, none, some w1157, some w1573, some w85, some w1349,
  none, none, none, some w1463, some w9218, some w1373, some w10168, none, none, none, none, none,
  none, none, some w264, some w168, none, none, none, some w1036, none, none, none, none,
  none, some w308, some w169, some w4161, some w4004, some w5856, none, none, none, none, none, none,
  some w1847, some w174, some w3678, some w7410, none, none, none, none, none, none, none, some w1979,
  some w167, some w29014, none, none, none, none, none, none, none, none, some w2171, some w161,
  none, none, none, none, none, none, none, none, none, some w2396, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2325, none, some w14575, none, none, some w9192, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4542, none, none, some w24950, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w25001
]
private def group21_pathWords12 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 371384883745, 0, 508224447025, 581519514145, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 508224446995,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 0, 661982054245, 696113460805, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696113448295, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157105, 14067210785, 18630611745, 22657143585, 27787500065, 31764026145, 36343880225,
  40926266145, 45507560225, 0, 0, 14049315234, 18630611730, 22657143570, 0, 31764026130,
  36344969634, 40926266130, 45507560210, 0, 0, 0, 18916942355, 23161578003, 27188109843,
  31751512595, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 0, 0, 43546867284, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945605733, 41376057189, 43546867269, 0, 0, 0,
  0, 0, 0, 32373871430, 36945605718, 41373878390, 43507090518, 0, 0,
  0, 0, 0, 0, 0, 36945605735, 41373877607, 43507090535, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877880, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506755465, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450722081, 0, 1984467745,
  0, 0, 2844222513, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023367493, 0, 0, 2719193157, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2721678439
]⟩

private def group21_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17765210546727, group21_pathWords12, 3, [0, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 40
  validPaths := (show group21_pathWords12.checked 17765210546727 = true from checked_of_cells (cells := group21_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells13 : List (Option (WordWitness 10)) := [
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
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w14598, none, none, some w2383, none, none, none, none,
  none, none, none, none, none, some w25000
]
private def group21_pathWords13 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2022904918, 0, 0, 2838631510, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2721678359
]⟩

private def group21_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17765210571279, group21_pathWords13, 3, [5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group21_pathWords13.checked 17765210571279 = true from checked_of_cells (cells := group21_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w1489, some w1, some w3, some w3701, some w182, some w132, none, some w614, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, some w25,
  none, none, some w921, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, none, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, some w1513, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w1494, none, none, none, none, none,
  none, none, none, none, none, some w1562, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w14, some w245, some w3061, some w1375,
  some w79, some w41, none, none, some w17, some w51, some w15, some w258, some w708, none, none, none,
  none, none, none, some w158, some w111, some w1373, some w2020, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w407, some w343, none, none, none, none, none,
  none, some w87, some w21, some w284, some w2080, some w734, none, none, none, none, none, none,
  some w96, some w23, some w5571, some w3547, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w2395, some w1794,
  none, none, none, none, none, none, none, none, none, some w2027, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1702, some w149, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w7783, none, none, some w11165, none, none, none,
  none, none, none, none, none, none, some w612
]
private def group21_pathWords14 : PathTable 10 := ⟨#[
  0, 169202981425, 251665994785, 298089816865, 371284548145, 434906896945, 508224447265, 0, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 508224446995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249636950, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249629000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700389414025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211909921, 27188110113, 31764027937, 36344965681,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27188110098, 31764027954,
  0, 0, 0, 0, 0, 0, 18630613539, 23211909651, 27188109843,
  31764027939, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 41390602309, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391981654, 43774346326, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391973704, 43774338376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43796288649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1418306337, 1737073441, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073221, 0, 0, 2586998853, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830
]⟩

private def group21_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039014769175, group21_pathWords14, 3, [0, 4, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group21_pathWords14.checked 18039014769175 = true from checked_of_cells (cells := group21_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w1301, some w84, some w132, some w807, some w110, some w13, none, none,
  none, some w2, some w1300, some w83, some w131, none, none, some w12, none, none, none, some w25,
  some w6538, some w322, some w921, none, none, none, none, none, none, none, some w77, none,
  none, none, none, some w419, none, none, none, none, none, some w66, none, some w967,
  some w1910, some w32366, none, none, none, none, none, none, some w74, none, none, some w4039,
  none, none, none, none, none, none, none, some w81, none, some w5366, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w6448, some w1216, some w1108, some w526,
  some w80, some w449, none, none, some w183, some w121, some w6447, some w1232, some w1157, some w1573, some w85, some w204,
  none, none, none, some w158, some w1120, some w1373, some w2020, none, none, none, none, none,
  none, none, some w264, some w168, none, none, none, some w1036, none, none, none, none,
  none, some w308, some w169, some w3282, some w2299, some w6163, none, none, none, none, none, none,
  some w336, some w174, some w3678, some w6165, none, none, none, none, none, none, none, some w385,
  some w167, some w13164, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1614, none, none, none, some w25002, none, none,
  none, none, none, none, none, none, none, some w12680
]
private def group21_pathWords15 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371322364705, 434991899425, 508224447265, 581519514145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 371322364690, 434991899410, 508224447250, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 371322364435, 434991899155, 508224446995,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 591129692005, 661982054245, 696113448805, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 696113460310, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696113448295, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 23207645985, 27186991905, 31764026145, 36344969761,
  40926266145, 45507564593, 0, 0, 14049315234, 18630611730, 23207645970, 27186991890, 31764026130,
  36344969634, 40926266130, 45507564594, 0, 0, 0, 18630613539, 22675038739, 27188109843,
  31764027939, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 0, 0, 43546867284, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945741669, 41373878117, 43507091269, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373878390, 43546866774, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43546854759, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073477, 0, 0, 0, 2721679173, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2744677462
]⟩

private def group21_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040088707623, group21_pathWords15, 3, [4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group21_pathWords15.checked 18040088707623 = true from checked_of_cells (cells := group21_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w3075, some w166, some w3, none, none, some w132, none, none, some w2469, none, none,
  some w26, some w2, some w13300, none, some w131, some w2999, some w228, some w579, none, none, none, some w25,
  some w19411, none, some w921, some w2837, some w227, some w56, none, none, none, none, some w27, none,
  none, none, some w598, some w3329, none, none, none, none, none, some w31, none, none,
  some w650, some w3576, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w5359, some w11755, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w130, some w116, some w14, some w245, some w1108, none,
  none, some w2765, none, none, some w613, some w121, some w15, some w258, some w1157, some w913, some w124, some w88,
  none, none, none, some w158, some w111, some w1373, some w2020, some w881, some w123, some w93, none, none,
  none, none, some w656, some w82, none, none, some w6143, some w1009, none, none, none, none,
  none, some w773, some w86, none, some w1057, some w7986, none, none, none, none, none, none,
  some w832, some w90, some w5283, some w19058, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3950, some w7254, none, none, none,
  some w611, none, none, none, none, none, some w8386, none, none, none, some w14675, none,
  none, none, none, none, none, none, none, none, some w14710
]
private def group21_pathWords16 : PathTable 10 := ⟨#[
  0, 181353801025, 217592587585, 298089816865, 0, 0, 508224447265, 0, 0,
  696749876545, 0, 0, 251665994770, 298089816850, 371384727970, 0, 508224447250, 581519358370,
  654820250530, 702637560850, 0, 0, 0, 298089816595, 371384724115, 0, 508224446995,
  581519354515, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662265427540, 726689936980, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 726689679205, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265415015, 696749475175, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 15729124673, 18630611745, 23211909921, 27188110113, 31764026145, 0,
  0, 43914847553, 0, 0, 15442793490, 18630611730, 23211909906, 27188110098, 31764026130,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27188109843,
  31764027939, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 0, 39495169620, 43790136916, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 41391589221, 45418121061, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 41391588438, 43546842198, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164411171, 1418306067,
  0, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  1450742548, 0, 0, 0, 2467853908, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2586974277
]⟩

private def group21_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040090542607, group21_pathWords16, 3, [2, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group21_pathWords16.checked 18040090542607 = true from checked_of_cells (cells := group21_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells17 : List (Option (WordWitness 10)) := [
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
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2244, some w2205, some w351, none, none, none, none, none, none,
  none, none, some w1991, some w427, none, none, none, none, none, none, none, none,
  none, some w4757
]
private def group21_pathWords17 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2301773159, 2467448167, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 2468632184,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2722457481
]⟩

private def group21_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040092639767, group21_pathWords17, 3, [6, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group21_pathWords17.checked 18040092639767 = true from checked_of_cells (cells := group21_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w9419, none, some w132, some w807, some w485, some w13, none, none,
  none, some w2, none, none, some w131, none, none, some w12, none, none, none, some w25,
  none, none, some w921, none, none, none, none, none, none, none, some w77, none,
  none, none, some w62, some w659, none, none, none, none, none, some w66, none, none,
  some w1910, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1163, some w325, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w14, some w245, some w1108, some w526,
  some w80, some w2764, none, none, some w183, some w121, some w15, some w258, some w1157, some w1573, some w85, some w204,
  none, none, none, some w158, some w111, some w1373, some w2020, none, some w3068, none, none, none,
  none, none, some w264, some w168, none, none, some w1345, some w326, none, none, none, none,
  none, some w308, some w169, none, some w282, some w1603, none, none, none, none, none, none,
  some w336, some w174, some w1623, some w1356, none, none, none, none, none, none, none, some w385,
  some w2213, some w2028, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w5576, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  some w2325, none, none, none, some w2163, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w12495, none, none, none, some w4120, none,
  none, none, none, none, none, none, none, none, some w7808
]
private def group21_pathWords18 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371384883745, 0, 508224447265, 581519514145, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 508224446995,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 661982054245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 662249686375, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 23211909921, 27188110113, 31764026145, 36344969761,
  40926266145, 43827755041, 0, 0, 14049315234, 18630611730, 23211909906, 27188110098, 31764026130,
  36344969634, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27188109843,
  31764027939, 0, 41381487939, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 0, 39479440980, 43774408276, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41390605398, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 40837006695, 45502121319, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43628516409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 1450722081, 0, 0,
  0, 2557891633, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450713396, 0, 0, 0, 2468902484, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2586912837
]⟩

private def group21_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040092639783, group21_pathWords18, 3, [0, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group21_pathWords18.checked 18040092639783 = true from checked_of_cells (cells := group21_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w13302, none, some w132, some w1592, some w38, some w847, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, some w25,
  none, none, some w921, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w215, some w419, none, none, none, none, none, some w4, none, none,
  some w196, some w1425, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w4861, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w245, some w1108, some w1375,
  some w1298, some w283, none, none, some w17, some w121, some w15, some w258, some w1157, none, some w267, some w1852,
  none, none, none, some w158, some w111, some w1373, some w2020, some w2170, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, some w1587, some w1130, none, none, none, none,
  none, some w191, some w21, none, some w1160, some w734, none, none, none, none, none, none,
  some w222, some w23, some w6151, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w9373, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7265, some w2205, some w351, none, none, none, none, none, none,
  none, none, some w1991, some w427, none, none, none, none, none, none, none, none,
  none, some w4757
]
private def group21_pathWords19 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371384822065, 0, 508224447265, 581519452465, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 508224446995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 661982312020, 696113460820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 726673950565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 661982299495, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27188110113, 31764026145, 36344965681,
  39601984545, 43896951841, 0, 0, 15729124674, 18630611730, 23211909906, 27188110098, 31764026130,
  0, 41398265154, 45424796994, 0, 0, 0, 18630613539, 23211909651, 27188109843,
  31764027939, 36344965779, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 41373894501, 43774150501, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41373893718, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43559319609, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2199012711, 2467448167, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 2468632184,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2722457481
]⟩

private def group21_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040096834071, group21_pathWords19, 3, [6, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group21_pathWords19.checked 18040096834071 = true from checked_of_cells (cells := group21_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w9419, none, some w132, some w807, some w110, some w13, none, none,
  none, some w2, none, none, some w131, none, none, some w12, none, none, none, some w25,
  none, none, some w921, none, none, none, none, none, none, none, some w77, none,
  none, none, some w215, some w419, none, none, none, none, none, some w66, none, none,
  some w1910, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w4861, some w5366, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w14, some w245, some w1108, some w526,
  some w80, some w449, none, none, some w183, some w121, some w15, some w258, some w1157, some w1573, some w85, some w204,
  none, none, none, some w158, some w111, some w1373, some w2020, none, none, none, none, none,
  none, none, some w264, some w168, none, none, some w1587, some w1130, none, none, none, none,
  none, some w308, some w169, none, some w1160, some w2451, none, none, none, none, none, none,
  some w336, some w174, some w6151, some w7410, none, none, none, none, none, none, none, some w385,
  some w167, some w7963, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  some w2325, none, none, none, some w2163, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724, none, none, none, some w3133, none,
  none, none, none, none, none, none, none, none, some w17685
]
private def group21_pathWords20 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371384883745, 0, 508224447265, 581519514145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 508224446995,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 661982312020, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 661982054245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982299495, 696113448295, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 23211909921, 27188110113, 31764026145, 36344969761,
  40926266145, 45507564593, 0, 0, 14049315234, 18630611730, 23211909906, 27188110098, 31764026130,
  36344969634, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27188109843,
  31764027939, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 0, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 41373894501, 43506763621, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373893718, 43507090518, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43507008871, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 1450722081, 0, 0,
  0, 2557891633, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372, 0, 0, 0, 2587391572, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2585868357
]⟩

private def group21_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040096834087, group21_pathWords20, 3, [0, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group21_pathWords20.checked 18040096834087 = true from checked_of_cells (cells := group21_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w5609, none, some w807, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  some w633, none, none, some w419, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w812, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w116, some w14, some w3830, some w275, some w526,
  some w80, some w141, none, none, some w183, some w121, some w15, some w6458, some w289, some w1573, some w85, some w142,
  none, none, none, some w158, some w111, none, some w1158, none, none, none, none, none,
  none, none, some w264, some w1571, some w2256, none, none, some w1036, none, none, none, none,
  none, some w752, some w169, none, none, some w1110, none, none, none, none, none, none,
  some w862, some w174, some w7399, some w1793, none, none, none, none, none, none, none, some w1053,
  some w167, some w6162, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, some w6833, none, some w1008,
  none, none, none, none, none, some w1538, none, none, none, some w2064, none, none,
  none, none, none, some w3519, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3139
]
private def group21_pathWords21 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444617431585, 0, 581519514145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  508292636980, 0, 0, 696113460820, 0, 0, 0, 0, 0,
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
  27256299828, 31768289844, 0, 0, 43546867284, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 0, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 41373882486, 43506751606, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 43507090791, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714626097, 0, 1166648097, 0, 0, 0,
  0, 0, 2844082977, 0, 0, 0, 1166648082, 0, 0,
  0, 0, 0, 2844082962, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844222772
]⟩

private def group21_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040105222951, group21_pathWords21, 3, [0, 1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group21_pathWords21.checked 18040105222951 = true from checked_of_cells (cells := group21_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w823, some w5609, some w431, some w807, some w2701, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w633, none, some w757, some w419, none, none, none, none, none, some w66, none, none,
  none, some w154, none, none, none, none, none, none, some w74, none, some w812, none,
  none, none, none, none, none, none, none, some w81, none, some w433, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w14, some w3830, some w275, some w1286,
  some w80, some w29297, none, none, some w183, some w121, some w15, some w6458, some w289, some w1573, some w85, some w204,
  none, none, none, some w158, some w111, none, some w1158, none, some w15319, none, none, none,
  none, none, some w264, some w1571, some w2256, some w266, some w7935, some w10363, none, none, none, none,
  none, some w308, some w169, some w7903, some w1182, some w2128, none, none, none, none, none, none,
  some w27317, some w174, some w3287, some w8635, none, none, none, none, none, none, none, some w27584,
  some w9340, some w15489, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w29098, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, none, none, none, some w5501, some w1538, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w12608, some w12731,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4124
]
private def group21_pathWords22 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361760323105, 444617431585, 517983196705, 581519514145, 662303176225,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  508292636980, 0, 662249568340, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 728085238375, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 23211909921, 27788589601, 31768290081, 36946859553,
  40926266145, 43827885601, 0, 0, 14049315234, 18630611730, 23211909906, 27788589474, 31768290066,
  36344969634, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  31768289811, 0, 41379398979, 0, 0, 0, 0, 0, 23211909684,
  27256299828, 31768289844, 36946650708, 39479310420, 45505454388, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36342240069, 40926057285, 45507552069, 0, 0, 0,
  0, 0, 0, 32300571174, 36945605718, 41376045174, 45505327398, 0, 0,
  0, 0, 0, 0, 0, 35772801639, 40890471015, 45505327719, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43595093049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 0, 0,
  0, 2587121185, 2844082977, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2555781428, 2844090932, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719171977
]⟩

private def group21_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040105224743, group21_pathWords22, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group21_pathWords22.checked 18040105224743 = true from checked_of_cells (cells := group21_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w704, some w5609, some w5067, some w807, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w633, none, some w2365, some w419, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w812, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w14, some w3830, some w275, some w526,
  some w80, some w449, none, none, some w183, some w121, some w15, some w6458, some w289, some w1573, some w85, some w204,
  none, none, none, some w158, some w111, none, some w1158, none, none, none, none, none,
  none, none, some w264, some w1571, some w2256, some w1143, some w13122, some w1036, none, none, none, none,
  none, some w308, some w169, none, some w8578, some w1110, none, none, none, none, none, none,
  some w336, some w174, some w3287, some w1793, none, none, none, none, none, none, none, some w385,
  some w167, some w6162, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2735,
  none, none, none, none, some w5219, some w1538, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6069, some w1943,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4124
]
private def group21_pathWords23 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361691126305, 444617431585, 507684362785, 581519514145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  508292636980, 0, 661982181460, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 23211909921, 27788589601, 31768290081, 36344969761,
  40926266145, 45507564593, 0, 0, 14049315234, 18630611730, 23211909906, 27788589474, 31768290066,
  36344969634, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  31768289811, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27256299828, 31768289844, 36945606228, 41376184404, 43546867284, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 41373886341, 43507091301, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41376045174, 43506751606, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43507090791, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166500641, 0, 0, 0,
  0, 2555656737, 2844082977, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2585867860, 2744677972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719171977
]⟩

private def group21_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040105226791, group21_pathWords23, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group21_pathWords23.checked 18040105226791 = true from checked_of_cells (cells := group21_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w5609, none, some w807, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w6545,
  some w633, some w426, none, some w419, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w812, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w6883, some w7843, some w116, some w14, some w3830, some w275, some w526,
  some w80, some w2153, none, none, some w183, some w121, some w15, some w6458, some w289, some w1573, some w85, some w2173,
  none, none, none, some w158, some w111, none, some w1158, none, none, none, none, none,
  none, none, some w264, some w1571, some w2256, some w1522, some w1226, some w1036, none, none, none, none,
  none, some w308, some w169, some w1218, none, some w1110, none, none, none, none, none, none,
  some w336, some w174, some w7949, some w1793, none, none, none, none, none, none, none, some w385,
  some w167, some w6162, none, none, none, none, none, none, none, none, some w6943, some w161,
  none, none, none, none, none, none, none, none, none, some w6952, none, none,
  none, none, none, none, none, none, none, none, none, some w6833, none, some w1008,
  none, none, none, none, none, some w1538, none, none, none, some w2064, none, none,
  none, none, none, some w3519, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w17946
]
private def group21_pathWords24 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444617431585, 0, 581519514145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 443206506580,
  508292636980, 591129704020, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434026801, 14870420001, 18630611745, 23211909921, 27788589601, 31768290081, 36344969761,
  40926266145, 45505475361, 0, 0, 14049315234, 18630611730, 23211909906, 27788589474, 31768290066,
  36344969634, 40926266130, 45505475346, 0, 0, 0, 18630613539, 23211909651, 0,
  31768289811, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27256299828, 31768289844, 36945753684, 41373890132, 43546867284, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945606501, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373890646, 43506751606, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43507090791, 0,
  0, 0, 0, 0, 0, 0, 0, 41373890136, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506951561, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714626097, 0, 1166648097, 0, 0, 0,
  0, 0, 2844082977, 0, 0, 0, 1166648082, 0, 0,
  0, 0, 0, 2844082962, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844092212
]⟩

private def group21_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040105353767, group21_pathWords24, 3, [0, 1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group21_pathWords24.checked 18040105353767 = true from checked_of_cells (cells := group21_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w24, some w5053, some w383, none, some w387, none, some w807, some w110, some w13, none, none,
  none, some w382, none, some w386, none, none, none, some w12, none, none, none, some w1219,
  none, some w1350, none, none, none, none, none, none, none, none, some w77, none,
  some w633, none, none, some w419, none, none, none, none, none, some w66, none, some w967,
  none, none, none, none, none, none, none, none, some w74, none, some w3883, some w4039,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w3003, none, none, none, none, none,
  none, none, none, none, none, some w4431, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9210, some w202, some w6903, some w2254, some w526,
  some w80, some w449, none, none, some w9200, some w9209, some w203, some w7325, some w2253, some w1573, some w85, some w204,
  none, none, none, some w9212, some w1120, some w12863, some w6912, none, none, none, none, none,
  none, none, some w264, some w1571, some w2256, none, none, some w1036, none, none, none, none,
  none, some w308, some w169, some w3282, some w2299, some w6163, none, none, none, none, none, none,
  some w336, some w174, some w15317, some w6165, none, none, none, none, none, none, none, some w385,
  some w167, some w29015, none, none, none, none, none, none, none, none, some w10286, some w9364,
  none, none, none, none, none, none, none, none, none, some w10311, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1895, none, none, some w5219, some w1538, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1670, some w12680, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4124
]
private def group21_pathWords25 : PathTable 10 := ⟨#[
  0, 182946518065, 225323817505, 306646197025, 0, 443548279585, 0, 581519514145, 654820260385,
  728121033505, 0, 0, 0, 306646197010, 0, 443548279570, 0, 0,
  0, 728121033490, 0, 0, 0, 306646196755, 0, 443548279315, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  508292636980, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 591129692005, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982050390, 696113460310, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982049880, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108148105,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 19165385505, 22675039009, 27721765665, 31231419169, 36344969761,
  40926266145, 45507564593, 0, 0, 14082738594, 19165385490, 22675038994, 27721765650, 31231419154,
  36344969634, 40926266130, 45507564594, 0, 0, 0, 19165387299, 22675038739, 27721767459,
  31231418899, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27256299828, 31768289844, 0, 0, 43546867284, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945741669, 41373878117, 43507091269, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41376053334, 43546866774, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43507090759, 0,
  0, 0, 0, 0, 0, 0, 0, 41376052824, 43506759256,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541554569, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1736786721, 0,
  0, 2555656737, 2844082977, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2585867350, 2744677462, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719171977
]⟩

private def group21_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040105484839, group21_pathWords25, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group21_pathWords25.checked 18040105484839 = true from checked_of_cells (cells := group21_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w5609, none, some w807, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w6546,
  some w633, none, none, some w419, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1245, some w812, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w1899, some w116, some w14, some w1971, some w275, some w526,
  some w80, some w973, none, none, some w183, some w121, some w15, some w2168, some w289, some w1573, some w85, some w993,
  none, none, none, some w1052, some w111, some w7327, some w1158, none, none, none, none, none,
  none, none, some w1599, some w1571, some w8503, none, none, some w1036, none, none, none, none,
  none, some w308, some w169, none, none, some w1110, none, none, none, none, none, none,
  some w336, some w174, some w2762, some w5854, none, none, none, none, none, none, none, some w1521,
  some w167, some w6162, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1822, none, none,
  none, none, none, none, none, none, none, none, none, some w6833, none, some w4116,
  none, none, none, none, none, some w1538, none, none, none, some w7768, none, none,
  none, none, none, some w3519, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1943
]
private def group21_pathWords26 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444617431585, 0, 581519514145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 443868127540,
  508292636980, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 661982042230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 14050433569, 18630611745, 23211909921, 27741758241, 31768290081, 36344969761,
  40926266145, 45507494689, 0, 0, 14049315234, 18630611730, 23211909906, 27741758226, 31768290066,
  36344969634, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27741757971,
  31768289811, 0, 0, 0, 0, 0, 0, 0, 23498203444,
  27256299828, 31551267124, 0, 0, 43546867284, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373877622, 43507091286, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 43507090791, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714626097, 0, 1165529889, 0, 0, 0,
  0, 0, 2844082977, 0, 0, 0, 1165529874, 0, 0,
  0, 0, 0, 2844082962, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2744677972
]⟩

private def group21_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040105746983, group21_pathWords26, 3, [0, 1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group21_pathWords26.checked 18040105746983 = true from checked_of_cells (cells := group21_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w5609, some w627, some w807, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w633, none, some w62, some w659, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w812, none,
  none, none, none, none, none, none, none, some w81, none, some w325, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w14, some w2668, some w275, some w526,
  some w80, some w2764, none, none, some w183, some w121, some w15, some w6458, some w289, some w1573, some w85, some w204,
  none, none, none, some w158, some w111, none, some w1158, none, some w3068, none, none, none,
  none, none, some w264, some w1571, some w2256, none, some w1345, some w326, none, none, none, none,
  none, some w308, some w169, none, some w282, some w1603, none, none, none, none, none, none,
  some w336, some w174, some w3287, some w1356, none, none, none, none, none, none, none, some w385,
  some w2213, some w2028, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w5576, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, none, none, none, some w24831, some w1538, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4120, some w2802,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4124
]
private def group21_pathWords27 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444617431585, 508219267105, 581519514145, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  508292636980, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 23211909921, 27182929953, 31768290081, 36344969761,
  40926266145, 43827755041, 0, 0, 14049315234, 18630611730, 23211909906, 27788589474, 31768290066,
  36344969634, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  31768289811, 0, 41381487939, 0, 0, 0, 0, 0, 23211909684,
  27256299828, 31768289844, 0, 39479440980, 43774408276, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41376045174, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 40837006695, 45502121319, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43628516409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 0, 0,
  0, 2587121697, 2844082977, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2468902484, 2737337940, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719171977
]⟩

private def group21_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040109416999, group21_pathWords27, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group21_pathWords27.checked 18040109416999 = true from checked_of_cells (cells := group21_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w5609, some w853, some w807, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w633, none, some w215, some w419, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w812, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w14, some w3830, some w275, some w526,
  some w80, some w449, none, none, some w183, some w121, some w15, some w6458, some w289, some w1573, some w85, some w204,
  none, none, none, some w158, some w111, none, some w1158, none, none, none, none, none,
  none, none, some w264, some w1571, some w2256, none, some w1587, some w1130, none, none, none, none,
  none, some w308, some w169, none, some w1160, some w1110, none, none, none, none, none, none,
  some w336, some w174, some w3287, some w1793, none, none, none, none, none, none, none, some w385,
  some w167, some w6162, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w5219, some w1538, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w3133, some w6865,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4124
]
private def group21_pathWords28 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444617431585, 508219136545, 581519514145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  508292636980, 0, 661982312020, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 23211909921, 27788589601, 31768290081, 36344969761,
  40926266145, 45507564593, 0, 0, 14049315234, 18630611730, 23211909906, 27788589474, 31768290066,
  36344969634, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  31768289811, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27256299828, 31768289844, 0, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 41373894501, 43507091301, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41376045174, 43506751606, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43507090791, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2555656737, 2844082977, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2587391572, 2721609300, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719171977
]⟩

private def group21_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040113611303, group21_pathWords28, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group21_pathWords28.checked 18040113611303 = true from checked_of_cells (cells := group21_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w9419, some w5609, some w30934, some w807, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, some w921, none, none, none, none, none, none, none, some w77, none,
  some w633, none, none, some w419, none, none, none, none, none, some w66, none, none,
  some w1910, none, none, none, none, none, none, none, some w74, none, some w812, none,
  none, none, none, none, none, none, none, some w81, some w11743, some w5366, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w1282, some w26772, some w1108, none,
  some w80, some w449, none, none, some w183, some w121, some w18204, some w6458, some w1157, some w1573, some w85, some w204,
  none, none, none, some w158, some w111, some w1373, some w1158, none, none, none, none, none,
  none, none, some w264, some w1571, some w2256, none, none, some w1036, none, none, none, none,
  none, some w308, some w169, none, some w4004, some w2451, none, none, none, none, none, none,
  some w336, some w174, some w11497, some w7410, none, none, none, none, none, none, none, some w385,
  some w167, some w13164, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w17264,
  none, none, some w11100, none, none, some w1538, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w1788, none, none, some w17740,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2588
]
private def group21_pathWords29 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 371384883745, 444617431585, 508286966305, 581519514145, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 508224446995,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  508292636980, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 661982054245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982053735, 696113448295, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 23211909681, 27250629153, 31764026145, 0,
  40926266145, 45507564593, 0, 0, 14049315234, 18630611730, 23211555234, 27788589474, 31764026130,
  36344969634, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27188109843,
  31768289811, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27256299828, 31768289844, 0, 0, 43546867284, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 41376057189, 43506763621, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373878358, 43507090518, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43546854759, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166647857, 0, 0, 1985495841,
  0, 0, 2844082977, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023366964, 0, 0, 2719193172, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2719171943
]⟩

private def group21_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17765244092967, group21_pathWords29, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group21_pathWords29.checked 17765244092967 = true from checked_of_cells (cells := group21_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w704, none, some w7461, some w807, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w265, none, none, some w419, none, none, none, none, none, some w66, some w1557, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1716, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1844, some w2116, some w116, some w12810, none, some w1901, some w12976,
  some w80, some w1334, none, none, some w183, some w121, some w4329, none, some w12933, some w1573, some w85, some w1358,
  none, none, none, some w1431, some w111, none, none, none, none, none, none, none,
  none, none, some w1968, some w168, some w2389, some w1143, none, some w1036, none, none, none, none,
  none, some w2332, some w169, none, none, some w1110, none, none, none, none, none, none,
  some w336, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, some w2548, none, none, none, none, none, none, none, none, some w1904, some w161,
  none, none, none, none, none, none, none, none, none, some w1998, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4533,
  some w1106, none, some w1499, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w8388, none, some w1788, none, none, none,
  none, none, none, none, none, none, some w4542
]
private def group21_pathWords30 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 361691126305, 0, 517095004705, 581519514145, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 509115241285, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982041735, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434087473, 14049384993, 18630611745, 22605765153, 0, 31763700257, 36058667553,
  40926266145, 45506446113, 0, 0, 14049315234, 18630611730, 22605695394, 0, 32318437794,
  36344969634, 40926266130, 45506446098, 0, 0, 0, 18631729683, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23229767988,
  27793170740, 31819702580, 36945606228, 0, 43546867284, 0, 0, 0, 0,
  0, 28078904133, 32373871429, 0, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43506751111, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877608, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751113, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164481313, 1450742561, 0, 2019902241,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1451860532, 0, 2023366964, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023367493
]⟩

private def group21_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17765260874279, group21_pathWords30, 3, [0, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group21_pathWords30.checked 17765260874279 = true from checked_of_cells (cells := group21_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w137, none, some w7461, some w807, some w110, some w13, none, none,
  none, some w2, some w136, none, none, none, none, some w12, none, none, none, some w25,
  some w744, none, none, none, none, none, none, none, none, none, some w77, none,
  none, none, none, some w419, none, none, none, none, none, some w66, some w1557, none,
  none, some w5089, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1716, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1844, none, some w116, some w1319, none, none, none,
  none, some w1334, none, none, none, some w121, some w1412, none, none, none, none, some w1358,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1968, none, none, none, none, some w1036, none, none, none, none,
  none, none, none, none, none, some w5856, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w11038, none, some w4533,
  some w9102, none, none, none, none, some w11234, none, none, none, some w14485, some w23672, none,
  none, none, none, some w11233, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w8388, none, none, none, none, some w1943,
  none, none, none, none, none, none, none, none, none, some w3264
]
private def group21_pathWords31 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 362514326305, 0, 517095004705, 581519514145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 509115241285, 0, 0, 696113460805, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982041735, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434087473, 0, 18630611745, 22657143585, 0, 0, 0,
  0, 45506446113, 0, 0, 0, 18630611730, 22657143570, 0, 0,
  0, 0, 45506446098, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23229767988,
  0, 0, 0, 0, 43546867284, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 43546867269, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714630193, 0, 1164481313, 1416139553, 0, 0,
  0, 0, 2844148513, 0, 0, 0, 1164481298, 1416139538, 0,
  0, 0, 0, 2844148498, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1451860532, 0, 0, 0, 0, 2744677972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2744677957
]⟩

private def group21_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040138785319, group21_pathWords31, 2, [0, 1, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group21_pathWords31.checked 18040138785319 = true from checked_of_cells (cells := group21_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, none, some w7461, some w807, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  none, none, some w215, some w419, none, none, none, none, none, some w66, some w1557, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1716, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1844, some w2116, some w116, some w14, some w1761, some w6918, some w526,
  some w80, some w1334, none, none, some w183, some w121, some w15, none, some w12933, some w1573, some w85, some w1358,
  none, none, none, some w1431, some w111, none, none, none, none, none, none, none,
  none, none, some w1968, some w168, some w2389, none, some w1587, some w1130, none, none, none, none,
  none, some w2332, some w169, none, some w1160, some w1110, none, none, none, none, none, none,
  some w336, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, some w2548, none, none, none, none, none, none, none, none, some w1904, some w161,
  none, none, none, none, none, none, none, none, none, some w1998, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1499, some w250, some w2430, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3958, some w2434, none, none, none, none, none, none, none,
  none, none, some w10049
]
private def group21_pathWords32 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 0, 517095004705, 581519514145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 661982312020, 696113460820, 0, 0, 0, 0, 0,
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
  0, 28078904133, 32373871429, 0, 41373894501, 43507091301, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43506751111, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877608, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751113, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2019902241,
  2271560481, 2556773153, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309178727, 2586002791, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586002792
]⟩

private def group21_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18040147165735, group21_pathWords32, 3, [0, 6, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group21_pathWords32.checked 18040147165735 = true from checked_of_cells (cells := group21_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, none, some w5609, some w7461, some w807, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w633, none, none, some w419, none, none, none, none, none, some w66, some w1557, none,
  none, none, none, none, none, none, none, none, some w74, none, some w812, none,
  none, none, none, none, none, none, none, some w81, some w7490, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1844, some w2116, some w116, some w1282, some w26947, some w1901, some w12976,
  some w80, some w1334, none, none, some w183, some w121, none, some w6458, some w12933, some w1573, some w85, some w1358,
  none, none, none, some w1431, some w111, none, some w1158, none, none, none, none, none,
  none, none, some w1968, some w1571, some w2389, none, none, some w1036, none, none, none, none,
  none, some w2332, some w169, none, none, some w1110, none, none, none, none, none, none,
  some w336, some w174, some w3287, some w1793, none, none, none, none, none, none, none, some w385,
  some w167, some w6162, none, none, none, none, none, none, none, none, some w1904, some w161,
  none, none, none, none, none, none, none, none, none, some w1998, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4533,
  none, none, some w1499, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w1788
]
private def group21_pathWords33 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 444617431585, 517095004705, 581519514145, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  508292636980, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 509115241285, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982042215, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434087473, 14049384993, 18630611745, 23211909681, 28005603873, 31763700257, 36058667553,
  40926266145, 45506446113, 0, 0, 14049315234, 18630611730, 0, 27788589474, 32318437794,
  36344969634, 40926266130, 45506446098, 0, 0, 0, 18631729683, 23211909651, 0,
  31768289811, 0, 0, 0, 0, 0, 0, 0, 23229767988,
  27256299828, 31819702580, 0, 0, 43546867284, 0, 0, 0, 0,
  0, 28078904133, 32373871429, 0, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41376045174, 43506751606, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43507090791, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877608, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751113, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164481313, 0, 0, 2019902241,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023366964
]⟩

private def group21_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17765294424615, group21_pathWords33, 3, [0, 3, 6]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group21_pathWords33.checked 17765294424615 = true from checked_of_cells (cells := group21_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w823, none, some w431, some w1733, some w110, some w13, none, none,
  none, some w2, none, none, none, some w1559, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w1495, none, none, none, none, some w77, none,
  some w72, none, none, some w461, none, none, none, none, none, some w66, none, some w11705,
  none, some w154, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w13461, none, none,
  none, none, none, none, none, none, some w94, some w1406, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2591, none, some w1501, some w14, none, some w3980, some w1286,
  some w80, some w449, none, none, some w1898, some w683, some w15, none, some w4151, none, some w85, some w204,
  none, none, none, some w678, some w111, none, some w12935, none, none, none, none, none,
  none, none, some w2593, some w168, some w4583, some w11408, none, some w1196, none, none, none, none,
  none, some w3393, some w169, none, some w1182, some w2128, none, none, none, none, none, none,
  some w3400, some w174, none, none, none, none, none, none, none, none, none, some w2811,
  some w167, some w2349, none, none, none, none, none, none, none, none, some w2761, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w17240,
  none, none, some w3130, none, none, some w1815, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w1788, none, none, some w2875,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2588
]
private def group21_pathWords34 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361760323105, 0, 517983196705, 581519485585, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 581519517970,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 696213005635, 0, 0, 0, 0, 371390554420, 0,
  517982987860, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690731845, 0, 581475832645, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 701243726215, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 726154892920, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9468016785, 0, 18162939425, 23211909921, 0, 31763671697, 36946859553,
  40926266145, 45507564593, 0, 0, 14049315090, 18630611250, 23211909906, 0, 31763704082,
  0, 40926266130, 45507564594, 0, 0, 0, 18630611235, 23211909651, 0,
  32364455235, 0, 0, 0, 0, 0, 0, 0, 23211872820,
  27793170740, 32364504660, 36342239540, 0, 45507551540, 0, 0, 0, 0,
  0, 27792581445, 32373871429, 0, 40926057285, 45507552069, 0, 0, 0,
  0, 0, 0, 32364442710, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36794746215, 41373877607, 45384680807, 0,
  0, 0, 0, 0, 0, 0, 0, 38960125560, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1126594705, 0, 0, 1985231393,
  0, 0, 2844222001, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023366964, 0, 0, 2844222004, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2719171943
]⟩

private def group21_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039266363943, group21_pathWords34, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group21_pathWords34.checked 18039266363943 = true from checked_of_cells (cells := group21_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w1328, some w614, some w11, none, none,
  none, some w2, none, none, none, none, none, some w1103, none, none, none, some w25,
  none, none, none, some w2694, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, some w461, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w2539, some w1375,
  some w79, some w41, none, none, some w1268, some w273, some w15, some w303, none, none, none, some w13173,
  none, none, none, some w1052, some w111, some w1121, some w7342, some w27701, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, none, some w1588, none, none, none, none,
  none, some w1479, some w21, none, none, some w1203, none, none, none, none, none, none,
  some w1502, some w23, some w1250, some w6958, none, none, none, none, none, none, none, some w286,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w355, some w9391,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w751, some w193, some w1671, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17600, some w2018, none, none, none, none, none, none, none, none,
  none, some w4125
]
private def group21_pathWords35 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 581519424145, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 700507972930, 0, 0, 0, 298089816595, 0, 0, 0,
  581519452435, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 31763610257, 36344965681,
  40926265905, 45507564577, 0, 0, 13313205570, 18648507154, 23211909906, 27238441746, 0,
  0, 0, 43781748034, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  31763638547, 36327041299, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 0, 43513312852, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 0, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 41390589302, 43790206806, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45385663864,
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
  0, 0, 0, 0, 0, 0, 0, 0, 2435990904,
  2735883640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067913
]⟩

private def group21_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039266886167, group21_pathWords35, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group21_pathWords35.checked 18039266886167 = true from checked_of_cells (cells := group21_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w30108, none, some w3, some w10382, none, some w4198, some w70, none, some w32400, none, none,
  none, some w2, none, some w19501, none, some w69, none, some w32595, none, none, none, some w25,
  none, some w19500, none, some w255, none, some w32377, none, none, none, none, some w30266, some w344,
  some w265, some w10423, some w10443, some w7026, none, none, none, none, none, none, none, some w1326,
  none, some w1934, none, none, none, none, none, none, some w31089, none, none, some w8084,
  none, none, none, none, none, none, none, some w31529, none, some w2229, none, none,
  none, none, none, none, none, none, some w31790, some w32836, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w18153, none, none, none, some w18677,
  none, some w29336, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w27747, none, some w30062, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w29799,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w11059,
  none, none, none, some w3262, none, some w1993, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w24291, none, some w17746,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3962
]
private def group21_pathWords36 : PathTable 10 := ⟨#[
  0, 181302498385, 0, 298089816865, 363335137825, 0, 517884754465, 581519909665, 0,
  696698573905, 0, 0, 0, 298089816850, 0, 444684637090, 0, 581519909650,
  0, 701816718610, 0, 0, 0, 298089816595, 0, 444684636835, 0,
  581519909395, 0, 696141842275, 0, 0, 0, 0, 348600563860, 444690800980,
  517981943380, 581516339860, 654818550100, 728120893780, 0, 0, 0, 0, 0,
  0, 0, 581482752325, 0, 696110254405, 0, 0, 0, 0,
  0, 0, 517884422710, 0, 0, 700638861430, 0, 0, 0,
  0, 0, 0, 0, 589569368935, 0, 696110107015, 0, 0,
  0, 0, 0, 0, 0, 0, 637016880760, 727008294520, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 19737754145, 0, 0, 0, 36848417313,
  0, 43863544913, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 36343259476, 0, 45507555668, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45438023288,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1233609505, 0, 0, 0,
  2303025953, 0, 2839896865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271420756, 0, 2721478804, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736871032
]⟩

private def group21_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18041145414215, group21_pathWords36, 2, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group21_pathWords36.checked 18041145414215 = true from checked_of_cells (cells := group21_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells37 : List (Option (WordWitness 10)) := [
  none, none, none, some w3, some w10382, some w30731, some w4198, some w70, none, some w15724, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, some w25,
  none, none, none, some w255, none, none, none, none, none, none, none, some w109,
  some w265, some w2558, none, some w801, none, none, none, none, none, none, none, some w1326,
  none, some w1934, none, none, none, none, none, none, none, none, none, some w2848,
  none, none, none, none, none, none, none, none, none, some w2229, none, none,
  none, none, none, none, none, none, none, some w15755, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w17982, some w18044, some w18153, some w1597, some w5536, some w1444, some w18677,
  some w8577, some w1037, none, none, none, some w51, some w1616, none, some w1465, some w903, none, some w19117,
  none, none, none, some w3651, some w111, some w4778, some w1432, some w2542, none, some w176, none, none,
  none, none, some w26340, some w9240, some w352, some w1143, some w2214, some w30063, none, none, none, none,
  none, some w146, some w27164, some w15176, none, some w897, none, none, none, none, none, none,
  some w18486, none, none, some w19095, none, none, none, none, none, none, none, some w18674,
  none, some w19239, none, none, none, none, none, none, none, none, some w18820, some w29800,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w11059,
  none, none, none, some w3262, none, some w1993, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w24290, none, some w17746,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1581
]
private def group21_pathWords37 : PathTable 10 := ⟨#[
  0, 0, 0, 298089816865, 363335137825, 444684642865, 517884754465, 581519909665, 0,
  701816718625, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  581519909395, 0, 0, 0, 0, 0, 0, 0, 444690797140,
  517981943380, 581517261460, 0, 728120889940, 0, 0, 0, 0, 0,
  0, 0, 581482752325, 0, 696110254405, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 700387203190, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 696110107015, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727009277560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10009212465, 14621951265, 19737754145, 22708445985, 27792790065, 32367797025, 36848417313,
  40926259761, 45507564081, 0, 0, 0, 18630613554, 22708445970, 0, 32367797010,
  36344994354, 0, 43863544914, 0, 0, 0, 19737760275, 23211909651, 27792790035,
  31764095507, 36344994339, 0, 45507564051, 0, 0, 0, 0, 22032054420,
  27793175124, 32373936724, 36945606228, 40926122580, 45507555924, 0, 0, 0, 0,
  0, 27793174821, 31726938437, 36342769989, 0, 45507555621, 0, 0, 0,
  0, 0, 0, 32367780150, 0, 0, 43794077814, 0, 0,
  0, 0, 0, 0, 0, 36848145255, 0, 45438079847, 0,
  0, 0, 0, 0, 0, 0, 0, 39814510200, 45438088824,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1233609505, 0, 0, 0,
  2303025953, 0, 2839896865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271416916, 0, 2721478804, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735887992
]⟩

private def group21_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18041145414279, group21_pathWords37, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group21_pathWords37.checked 18041145414279 = true from checked_of_cells (cells := group21_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w137, none, some w4198, some w70, some w110, some w13, none, none,
  none, some w2, some w136, none, none, some w69, none, some w12, none, none, none, some w25,
  some w744, none, none, some w255, none, none, none, none, none, none, some w77, none,
  some w265, none, none, none, none, none, none, none, none, some w66, some w6555, some w1326,
  none, some w1934, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w2229, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2071, some w2439, some w340, some w1156, some w5812, some w1444, some w3536,
  some w80, some w1275, none, none, some w183, some w359, some w1174, none, some w1465, some w3535, some w85, some w1349,
  none, none, none, some w1463, some w111, none, some w1432, some w10212, none, none, none, none,
  none, none, some w264, some w168, some w1374, some w1143, none, some w19032, none, none, none, none,
  none, some w308, some w169, some w10230, none, some w11555, none, none, none, none, none, none,
  some w1847, some w174, none, some w2818, none, none, none, none, none, none, none, some w1979,
  some w167, some w15373, none, none, none, none, none, none, none, none, some w2171, some w161,
  none, none, none, none, none, none, none, none, none, some w2396, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w12550, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4973
]
private def group21_pathWords38 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 362514326305, 0, 517884754465, 581519909665, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 581519909650,
  0, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  581519909395, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517981943365, 581482752325, 0, 696110254405, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696110107015, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157105, 14067210785, 18916942625, 23211885345, 27792783905, 32367797025, 36344275745,
  40926266145, 45507560225, 0, 0, 14049315234, 18916942610, 23211885330, 0, 32367797010,
  36344275730, 40926266130, 45507560210, 0, 0, 0, 18916942355, 23211909651, 0,
  31764095507, 36344275475, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373880404, 36945606228, 0, 43506890900, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945606213, 0, 43543660869, 0, 0, 0,
  0, 0, 0, 32373871430, 36945605718, 0, 43506767990, 0, 0,
  0, 0, 0, 0, 0, 36945605735, 41373877607, 43543513479, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877880, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506755465, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2022990625,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309100391
]⟩

private def group21_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18041145422375, group21_pathWords38, 3, [0, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group21_pathWords38.checked 18041145422375 = true from checked_of_cells (cells := group21_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w1362, some w84, none, some w70, none, none, none, none,
  some w26, some w2, some w1361, some w83, none, some w69, none, some w50, none, none, none, none,
  none, none, none, none, none, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w833, some w694,
  none, some w825, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2876, some w130, some w340, some w2745, some w2387, some w320, some w3536,
  none, none, none, none, some w1478, some w359, some w2744, some w2386, some w328, some w3535, some w124, some w88,
  none, none, none, none, some w3146, none, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, none, none, none, none, none, none, none, none,
  none, some w239, some w86, some w2339, some w1948, some w3172, none, none, none, none, none, none,
  some w1420, some w90, none, some w1770, none, none, none, none, none, none, none, some w1645,
  some w113, none, none, none, none, none, none, none, none, none, some w1768, some w114,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, some w7756, none, none,
  some w5206, none, none, none, none, none, none, none, none, none, some w8384
]
private def group21_pathWords39 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 370567389985, 434991899425, 0, 581519909665, 0,
  0, 0, 0, 251665994770, 298089816850, 370567389970, 434991899410, 0, 581519909650,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 591147386725, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004865, 15729124673, 18916942625, 23207715617, 26970006305, 31764095777, 36344275745,
  0, 0, 0, 0, 15729124370, 18916942610, 23207715602, 26970006290, 31764095762,
  36344275730, 40926265650, 45507564562, 0, 0, 0, 0, 23211884835, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946711653, 41391572837, 43776575333, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711638, 0, 43789883510, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572600, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 598312769, 0, 0, 1447666465, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1447666450
]⟩

private def group21_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706726927, group21_pathWords39, 3, [0, 1, 4]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group21_pathWords39.checked 17903706726927 = true from checked_of_cells (cells := group21_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w30382, some w7446, none, some w8048, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  some w6536, some w322, none, some w255, none, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, some w1405, some w967,
  none, some w1151, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2071, some w2439, some w209, some w1156, some w2251, some w10174, some w4592,
  some w80, some w1275, none, none, some w183, none, some w1174, none, none, none, some w85, some w1349,
  none, none, none, some w1463, some w8478, some w11313, some w1432, some w10212, none, none, none, none,
  none, none, some w264, some w168, none, none, none, none, none, none, none, none,
  none, some w308, some w169, some w4161, some w2299, some w3683, none, none, none, none, none, none,
  some w1847, some w174, none, some w2818, none, none, none, none, none, none, none, some w1979,
  some w167, none, none, none, none, none, none, none, none, none, some w2171, some w161,
  none, none, none, none, none, none, none, none, none, some w2396, none, none,
  none, none, none, none, none, none, none, none, none, none, some w11042, none,
  some w23725, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w17315
]
private def group21_pathWords40 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 370567389745, 434991899185, 0, 581519909425, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 370567389715, 434991899155, 0,
  581519909395, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 591129692005, 0, 696108287845, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157105, 14067210785, 18630613537, 23211885345, 27186993697, 31764095537, 36344994337,
  40926266145, 45507560225, 0, 0, 14049315234, 0, 23211885330, 0, 0,
  0, 40926266130, 45507560210, 0, 0, 0, 18916942355, 23207715347, 26970006035,
  31764095507, 36344275475, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945605733, 41373878117, 43541694309, 0, 0, 0,
  0, 0, 0, 32373871430, 36945605718, 0, 43506767990, 0, 0,
  0, 0, 0, 0, 0, 36945605735, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877880, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506755465, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 880319009, 0, 1450482209, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1447666195
]⟩

private def group21_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17766267773479, group21_pathWords40, 3, [0, 2, 4]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group21_pathWords40.checked 17766267773479 = true from checked_of_cells (cells := group21_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w13265, some w15509, some w3, some w137, none, none, some w70, none, none, none, none,
  some w10374, some w2, some w136, none, some w19544, some w69, some w19732, some w11773, none, none, none, some w25,
  some w744, none, some w19543, some w255, some w19731, some w13483, none, none, none, none, some w15533, none,
  none, none, some w598, none, none, none, none, none, none, some w15560, some w31002, none,
  some w5910, none, none, none, none, none, none, none, some w15593, none, none, none,
  none, none, none, none, none, none, none, some w15612, none, some w8746, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6585, none, none, none, none, none, none,
  none, none, none, none, none, some w25761, some w25929, some w340, some w14, none, some w320, some w3536,
  none, none, none, none, some w26081, some w359, some w15, some w26741, some w328, some w3535, some w15271, some w11605,
  none, none, none, some w1463, some w111, some w26740, some w1432, some w10212, some w18822, some w10350, none, none,
  none, none, some w14974, some w18333, none, none, some w2449, some w1009, none, none, none, none,
  none, some w15028, some w15090, some w27515, some w8580, some w6173, none, none, none, none, none, none,
  some w27283, some w15145, none, some w11573, none, none, none, none, none, none, none, some w27516,
  none, some w29217, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w11549, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w17315, none, some w24006, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w24079
]
private def group21_pathWords41 : PathTable 10 := ⟨#[
  0, 153163753345, 217588262785, 298089816865, 362514326305, 0, 0, 581519909665, 0,
  0, 0, 0, 251596797970, 298089816850, 362514326290, 0, 508225393570, 581519909650,
  637105869730, 727013884210, 0, 0, 0, 298089816595, 362514326035, 0, 508225393315,
  581519909395, 637105869475, 727013884195, 0, 0, 0, 0, 371381709460, 0,
  0, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444549212485, 515717633125, 0, 662265427525, 0, 0, 0, 0, 0,
  0, 0, 515717633110, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 554900735335, 0, 700642313575, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700642190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9572738945, 13599270785, 18916942625, 23211909921, 0, 31764095777, 36344275745,
  0, 0, 0, 0, 15724869650, 18916942610, 23211909906, 27189056418, 31764095762,
  36344275730, 39819116850, 45438367762, 0, 0, 0, 18916942355, 23211909651, 27189056163,
  31764095507, 36344275475, 39819116835, 45438367763, 0, 0, 0, 0, 23211354772,
  27784325780, 0, 0, 41374217812, 43790136916, 0, 0, 0, 0,
  0, 27784292677, 32232352069, 34681295973, 41374217797, 43790136901, 0, 0, 0,
  0, 0, 0, 32232352070, 34681295958, 0, 43790144598, 0, 0,
  0, 0, 0, 0, 0, 34681295975, 0, 43790144615, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43512194377, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1447666195,
  0, 1984537107, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2014488901
]⟩

private def group21_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18041147515399, group21_pathWords41, 3, [2, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group21_pathWords41.checked 18041147515399 = true from checked_of_cells (cells := group21_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w7443, some w1370, none, some w70, some w614, some w11, none, none,
  none, some w2, none, some w30583, none, some w69, none, none, none, none, none, some w25,
  none, some w4021, none, some w255, none, some w0, none, none, none, none, some w7, none,
  none, some w311, none, none, none, none, none, none, none, some w4, none, some w31527,
  none, some w178, none, none, none, none, none, none, some w5, some w15621, some w4421, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w13452, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12876, none, some w4592,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w23, none, some w1390, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w37,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1917, none, some w751, none, some w5225, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2658, none, some w25547, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w12710
]
private def group21_pathWords42 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390163505, 434902833265, 0, 581519909665, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 435025286050, 0, 581519909650,
  0, 0, 0, 0, 0, 298089816595, 0, 434910103315, 0,
  581519909395, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 589528504165, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 580142142550, 654734664790, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700641072280, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 27792779825, 0, 36344994337,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946650198, 0, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699324705, 0,
  2271560241, 0, 2737067633, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2266178646, 0, 2839687542, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839687544
]⟩

private def group21_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18041145442839, group21_pathWords42, 2, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group21_pathWords42.checked 18041145442839 = true from checked_of_cells (cells := group21_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w2129, some w3076, some w3, none, some w15552, some w3081, some w70, some w13402, some w616, none, none,
  none, some w2, none, none, none, some w69, none, some w615, none, none, none, some w25,
  none, none, none, some w255, none, none, none, none, none, none, some w13299, none,
  none, some w97, some w215, some w814, none, none, none, none, none, some w13330, none, none,
  none, none, none, none, none, none, none, none, some w13345, some w2309, none, some w3731,
  none, none, none, none, none, none, none, some w13362, none, some w1753, none, none,
  none, none, none, none, none, none, none, some w15756, none, none, none, none,
  none, none, none, none, none, some w672, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w18282, some w1995, some w4592,
  none, some w7988, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w27051, some w12969, none, some w11548, none, none, none, none, none, none, none, some w15149,
  none, some w19057, none, none, none, none, none, none, none, none, none, some w15456,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w9108, some w17425, some w5493, none, some w5791, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w23947, some w17497, none, some w24997, none, none, none, none,
  none, none, none, some w24210, none, some w25219, none, none, none, none, none, none,
  none, none, none, some w25027
]
private def group21_pathWords43 : PathTable 10 := ⟨#[
  0, 182877321265, 242503424545, 298089816865, 0, 435027150625, 508225403425, 581519909665, 637105879585,
  727013884705, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 727013884690, 0, 0, 0, 298089816595, 0, 0, 0,
  581519909395, 0, 0, 0, 0, 0, 0, 371383675540, 0,
  0, 591146415700, 661982312020, 728048498260, 0, 0, 0, 0, 0,
  444580669765, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 516220949590, 580378072150, 0, 700389561430, 0, 0, 0,
  0, 0, 0, 0, 562953799015, 0, 696112465255, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727013859640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696112342345,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 27189066273, 31764087585, 36344994337,
  0, 45438366257, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 30622127190, 35184612438, 0, 43507029078, 0, 0,
  0, 0, 0, 0, 0, 35209692519, 0, 43545871719, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45438366264,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699316513, 1985255969,
  2303026977, 0, 2839897889, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 1916310614, 2200605782, 0, 2721616982, 0,
  0, 0, 0, 0, 0, 0, 2208908647, 0, 2743682407,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2725663896
]⟩

private def group21_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18041153864199, group21_pathWords43, 2, [0, 5, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group21_pathWords43.checked 18041153864199 = true from checked_of_cells (cells := group21_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w1228, none, some w132, some w70, some w110, some w13, none, none,
  some w26, some w2, some w1227, none, some w131, some w69, some w228, some w12, none, none, none, some w25,
  some w5603, none, some w921, some w255, some w227, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  some w650, some w825, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w1156, some w2147, some w320, some w526,
  some w80, some w449, none, none, some w183, some w51, some w1174, some w2146, some w328, some w903, some w85, some w88,
  none, none, none, some w158, some w111, some w7870, some w1432, some w2542, some w123, some w93, none, none,
  none, none, some w563, some w82, none, none, none, none, none, none, none, none,
  none, some w675, some w86, none, some w6153, some w1542, none, none, none, none, none, none,
  some w725, some w90, some w1873, some w1770, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w7254, none, none, none,
  some w611, some w5795, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w8438, some w24956, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group21_pathWords44 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371385279265, 0, 508224447265, 581519909665, 654820260385,
  728121033505, 0, 0, 251665994770, 298089816850, 371385279250, 0, 508224447250, 581519909650,
  654820250530, 728121033490, 0, 0, 0, 298089816595, 371385278995, 0, 508224446995,
  581519909395, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211885345, 27787895585, 31764095777, 36344969761,
  40926266145, 45507564593, 0, 0, 14049315234, 18630613554, 23211885330, 27787895570, 31764095762,
  36344994354, 40926266130, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27787895315,
  31764095507, 36344994339, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 0, 41373960037, 43789879141, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 41391573110, 43789883510, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1418306067,
  0, 0, 0, 2557891603, 2844222787, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2587133797, 2719254373, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group21_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18041162187311, group21_pathWords44, 3, [2, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group21_pathWords44.checked 18041162187311 = true from checked_of_cells (cells := group21_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w1228, some w84, some w132, some w70, some w110, some w13, none, none,
  none, some w2, some w1227, some w83, some w131, some w69, none, some w12, none, none, none, some w25,
  some w5603, some w322, some w921, some w255, none, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, none, some w967,
  some w1910, some w1151, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w1156, some w2147, some w320, some w526,
  some w80, some w449, none, none, some w183, some w51, some w1174, some w2146, some w328, some w903, some w85, some w204,
  none, none, none, some w158, some w8478, some w7870, some w1432, some w2542, none, none, none, none,
  none, none, some w264, some w168, none, none, none, none, none, none, none, none,
  none, some w308, some w169, some w3282, some w2299, some w2451, none, none, none, none, none, none,
  some w336, some w174, some w3678, some w2818, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4307, none,
  none, some w1021, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2111
]
private def group21_pathWords45 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371385279265, 434991899425, 508224447265, 581519909665, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 371385279250, 434991899410, 508224447250, 581519909650,
  0, 728121033490, 0, 0, 0, 298089816595, 371385278995, 434991899155, 508224446995,
  581519909395, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 591129692005, 661982054245, 696108287845, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211885345, 27787895585, 31764095777, 36344969761,
  40926266145, 45507564593, 0, 0, 14049315234, 18630613554, 23211885330, 27787895570, 31764095762,
  36344994354, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23207715347, 27787895315,
  31764095507, 36344994339, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945741669, 41373878117, 43506763621, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373878390, 43506767990, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450722066, 0,
  0, 2271560466, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309100357
]⟩

private def group21_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18041162449447, group21_pathWords45, 3, [1, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group21_pathWords45.checked 18041162449447 = true from checked_of_cells (cells := group21_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, some w1228, none, some w132, some w70, none, none, none, none,
  some w26, some w2, some w1227, none, some w131, some w69, some w228, some w50, none, none, none, some w25,
  some w5603, none, some w921, some w255, some w227, some w56, none, none, none, none, some w27, none,
  none, none, some w598, none, none, none, none, none, none, some w31, none, none,
  some w650, some w825, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w5359, some w8746, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w6585, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, some w2147, some w320, some w4592,
  none, none, none, none, none, some w51, some w15, some w2146, some w328, some w903, some w124, some w88,
  none, none, none, some w158, some w111, some w7870, some w1432, some w2542, some w123, some w93, none, none,
  none, none, some w563, some w82, none, none, some w2449, some w1009, none, none, none, none,
  none, some w675, some w86, none, some w1057, some w1542, none, none, none, none, none, none,
  some w725, some w90, some w5283, some w11573, none, none, none, none, none, none, none, some w781,
  some w113, some w8604, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w11549, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14591, none,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4548
]
private def group21_pathWords46 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 371385279265, 0, 508224447265, 581519909665, 0,
  0, 0, 0, 251665994770, 298089816850, 371385279250, 0, 508224447250, 581519909650,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 371385278995, 0, 508224446995,
  581519909395, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265415015, 700642313575, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700642190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 27787895585, 31764095777, 36344994337,
  0, 0, 0, 0, 0, 18630613554, 23211909906, 27787895570, 31764095762,
  36344994354, 40926265650, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27787895315,
  31764095507, 36344994339, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 0, 41374217812, 43790136916, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 0, 41391589221, 43789879141, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 41391588438, 43790144598, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43790124391, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43512194377, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2018091539, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2585871719
]⟩

private def group21_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18041164284431, group21_pathWords46, 3, [2, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group21_pathWords46.checked 18041164284431 = true from checked_of_cells (cells := group21_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w2129, some w1, some w3, some w1228, none, some w132, some w70, some w38, some w616, none, none,
  none, some w2, some w1227, none, some w131, some w69, none, some w615, none, none, none, some w25,
  some w5603, none, some w921, some w255, none, some w0, none, none, none, none, some w7, none,
  none, none, some w215, none, none, none, none, none, none, some w4, none, none,
  some w196, some w1331, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w4861, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w672, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1318, some w14, some w2147, some w1995, some w4592,
  some w1980, some w283, none, none, some w17, some w51, some w15, some w2146, some w2119, some w903, some w1997, some w3689,
  none, none, none, some w158, some w280, some w7870, some w1432, some w2542, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, some w1587, some w1130, none, none, none, none,
  none, some w87, some w21, none, some w4170, some w7428, none, none, none, none, none, none,
  some w96, some w23, some w6151, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w11557, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w2737, some w751, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7265, some w2113, none, none, none, none, none, none, none,
  none, none, some w6413
]
private def group21_pathWords47 : PathTable 10 := ⟨#[
  0, 182877321265, 251665994785, 298089816865, 371385279265, 0, 508224447265, 581519909665, 662372242465,
  727013884705, 0, 0, 0, 298089816850, 371385279250, 0, 508224447250, 581519909650,
  0, 727013884690, 0, 0, 0, 298089816595, 371385278995, 0, 508224446995,
  581519909395, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 661982312020, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 726958049125, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 661982299495, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696112342345,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630588961, 23211909921, 27787895585, 31764087585, 36344994337,
  39819117345, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 27787895570, 31764087570,
  36344994354, 39819117330, 45438367794, 0, 0, 0, 18630613539, 23211885075, 27787895315,
  31764095507, 36344994339, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 39763281765, 45435029349, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41373893718, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43545748809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985250081,
  2271560241, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2199012711, 2553431399, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586072696
]⟩

private def group21_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18041170575895, group21_pathWords47, 3, [0, 6, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group21_pathWords47.checked 18041170575895 = true from checked_of_cells (cells := group21_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w24, some w3076, some w3, some w1228, none, some w132, some w70, some w110, some w13, none, none,
  none, some w2, some w1227, none, some w131, some w69, none, some w12, none, none, none, some w25,
  some w5603, none, some w921, some w255, none, none, none, none, none, none, some w77, none,
  none, none, some w215, none, none, none, none, none, none, some w66, none, none,
  some w1910, some w1151, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w4861, some w1753, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w672, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1318, some w1156, some w2147, some w1995, some w526,
  some w80, some w449, none, none, some w12770, some w51, some w1174, some w2146, some w2119, some w903, some w85, some w204,
  none, none, none, some w158, some w111, some w7870, some w1432, some w2542, none, none, none, none,
  none, none, some w264, some w168, none, none, some w1587, some w1130, none, none, none, none,
  none, some w308, some w169, none, some w1160, some w2451, none, none, none, none, none, none,
  some w336, some w174, some w6151, some w11548, none, none, none, none, none, none, none, some w385,
  some w167, some w7963, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w11557, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w2737, some w250, some w2163, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3958, some w2434, none, none, none, none, none, none, none,
  none, none, some w1868
]
private def group21_pathWords48 : PathTable 10 := ⟨#[
  0, 182946518065, 242503424545, 298089816865, 371385279265, 0, 508224447265, 581519909665, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 371385279250, 0, 508224447250, 581519909650,
  0, 728121033490, 0, 0, 0, 298089816595, 371385278995, 0, 508224446995,
  581519909395, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 661982312020, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 661982054245, 696108287845, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982299495, 696112465255, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696112342345,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630588961, 23211885345, 27787895585, 31764087585, 36344969761,
  40926266145, 45507564593, 0, 0, 15156464034, 18630613554, 23211885330, 27787895570, 31764087570,
  36344994354, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27787895315,
  31764095507, 36344994339, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 0, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 41373894501, 43506763621, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373893718, 43507029078, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43507008871, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43545748809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985250081,
  2271560481, 2557891633, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309178727, 2586002791, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587121272
]⟩

private def group21_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18041170575911, group21_pathWords48, 3, [0, 6, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group21_pathWords48.checked 18041170575911 = true from checked_of_cells (cells := group21_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w1228, some w299, some w10411, some w70, some w110, some w13, none, none,
  none, some w2, some w1227, some w298, some w10410, some w69, none, some w12, none, none, none, some w25,
  some w5603, some w1075, some w30935, some w255, none, none, none, none, none, none, some w77, none,
  some w633, none, none, none, none, none, none, none, none, some w66, none, none,
  some w1910, some w1151, none, none, none, none, none, none, some w74, none, some w812, none,
  none, none, none, none, none, none, none, some w81, some w11743, some w3093, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w1156, some w11325, some w7346, some w526,
  some w80, some w449, none, none, some w183, some w51, some w1174, some w11324, some w7345, some w903, some w85, some w204,
  none, none, none, some w158, some w111, some w26773, some w1432, some w2542, none, none, none, none,
  none, none, some w264, some w1571, some w2256, none, none, none, none, none, none, none,
  none, some w308, some w169, none, some w4004, some w2451, none, none, none, none, none, none,
  some w336, some w174, some w11497, some w11545, none, none, none, none, none, none, none, some w385,
  some w167, some w13161, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w12539, none, none, some w3519, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2588
]
private def group21_pathWords49 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371385279265, 444617827105, 508287361825, 581519909665, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 371385279250, 444617827090, 508287361810, 581519909650,
  0, 728121033490, 0, 0, 0, 298089816595, 371385278995, 444617826835, 508287361555,
  581519909395, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  508292636980, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 661982054245, 696108287845, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982053735, 696108287335, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211885345, 27251024673, 31768265505, 36344969761,
  40926266145, 45507564593, 0, 0, 14049315234, 18630613554, 23211885330, 27251024658, 31768265490,
  36344994354, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27251024403,
  31764095507, 36344994339, 0, 0, 0, 0, 0, 0, 23211909684,
  27256299828, 31768289844, 0, 0, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 41376057189, 43506763621, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373878358, 43506767958, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43506763111, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1985495826, 0, 0, 2844082962, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2719171943
]⟩

private def group21_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18041195741735, group21_pathWords49, 3, [1, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group21_pathWords49.checked 18041195741735 = true from checked_of_cells (cells := group21_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w704, none, none, some w8048, none, some w13, none, none,
  none, none, none, none, none, some w3308, none, some w12, none, none, none, some w25,
  none, none, none, some w255, none, some w1495, none, none, none, none, some w77, none,
  some w265, none, none, some w5367, none, none, none, none, none, some w66, none, some w1326,
  none, some w8742, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w2229, none, none,
  none, none, none, none, none, none, some w94, some w1406, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2591, none, some w3821, some w1156, none, some w1444, some w27745,
  some w80, some w449, none, none, some w1898, some w683, some w1174, none, some w1465, some w5826, some w85, some w204,
  none, none, none, some w678, some w111, none, some w1432, some w5553, none, none, none, none,
  none, none, some w2593, some w168, some w4788, some w1143, none, some w10310, none, none, none, none,
  none, some w3393, some w169, some w18611, none, some w11555, none, none, none, none, none, none,
  some w3400, some w174, none, some w2818, none, none, none, none, none, none, none, some w2811,
  some w167, some w2349, none, none, none, none, none, none, none, none, some w2761, some w29034,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w17311, none, none, some w250, none, some w1993, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2111, none, some w4131, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6082
]
private def group21_pathWords50 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 361691126305, 0, 0, 581519909425, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 581519481250,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  581519909395, 0, 696213005635, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 0, 0, 696616777300, 0, 0, 0, 0, 0,
  444690731845, 0, 581482752325, 0, 696213005125, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696110107015, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 726154892920, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9468016785, 0, 18093742625, 23211885345, 0, 32367797025, 36342897185,
  40926266145, 45507564593, 0, 0, 14049315090, 18630611250, 23211885330, 0, 32367797010,
  36344992050, 40926266130, 45507564594, 0, 0, 0, 18630611235, 23211909651, 0,
  31764095507, 36344992035, 0, 0, 0, 0, 0, 0, 23211872820,
  27793170740, 32364443220, 36945606228, 0, 43513312820, 0, 0, 0, 0,
  0, 27792581445, 32373871429, 36342733125, 0, 43543660869, 0, 0, 0,
  0, 0, 0, 32364442710, 36945605718, 0, 43506767990, 0, 0,
  0, 0, 0, 0, 0, 36794746215, 41373877607, 45384680807, 0,
  0, 0, 0, 0, 0, 0, 0, 38960125560, 43513034360,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1446287905, 0, 0,
  2271560481, 0, 2839896865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309100357, 0, 2844222277, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2836543096
]⟩

private def group21_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17766535942695, group21_pathWords50, 3, [0, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group21_pathWords50.checked 17766535942695 = true from checked_of_cells (cells := group21_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, some w137, none, none, some w70, none, none, none, none,
  some w26, some w2, some w136, none, none, some w69, some w228, some w50, none, none, none, some w25,
  some w744, none, none, some w255, some w227, some w56, none, none, none, none, some w27, none,
  none, none, none, some w461, none, none, none, none, none, some w31, some w833, none,
  none, some w5632, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w6586, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w340, some w14, none, some w320, some w3536,
  none, none, none, none, some w1478, some w359, some w15, some w10156, some w328, some w3535, some w124, some w88,
  none, none, none, some w1463, some w111, some w9237, some w1432, some w10212, some w123, some w93, none, none,
  none, none, some w563, some w82, none, none, none, some w1588, none, none, none, none,
  none, some w675, some w86, some w2339, none, some w8595, none, none, none, none, none, none,
  some w1420, some w90, none, some w1770, none, none, none, none, none, none, none, some w1645,
  some w113, some w10324, none, none, none, none, none, none, none, none, some w1768, some w29220,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w12569,
  none, some w6087, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w10063
]
private def group21_pathWords51 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 362514326305, 0, 0, 581519909665, 0,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 0, 0, 581519909650,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  581519909395, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 0, 0, 700643309125, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700643038840, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18916942625, 23211909921, 0, 31764095777, 36344275745,
  0, 0, 0, 0, 15729124370, 18916942610, 23211909906, 27792774050, 31764095762,
  36344275730, 40926265650, 45507564562, 0, 0, 0, 18916942355, 23211909651, 27792773795,
  31764095507, 36344275475, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 0, 0, 43513312852, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36946711653, 0, 43513312837, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711638, 0, 43789883510, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 41391572327, 43790189927, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572600, 43790190200,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271562003, 0, 2844222483, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736866936
]⟩

private def group21_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18041413853711, group21_pathWords51, 3, [2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group21_pathWords51.checked 18041413853711 = true from checked_of_cells (cells := group21_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, some w84, none, some w70, none, none, none, none,
  some w26, some w2, some w3702, some w83, none, some w69, some w228, some w50, none, none, none, some w25,
  some w3864, some w322, none, some w255, some w227, some w56, none, none, none, none, some w27, none,
  none, none, none, some w461, none, none, none, none, none, some w31, none, some w694,
  none, some w825, none, none, none, none, none, none, some w34, none, none, some w3885,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w6586, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w2745, some w2251, some w320, some w4592,
  none, none, none, none, none, some w683, some w2744, some w4774, some w328, some w5826, some w124, some w88,
  none, none, none, some w678, some w8478, some w4335, some w1432, some w5553, some w123, some w93, none, none,
  none, none, some w563, some w82, none, none, none, some w1588, none, none, none, none,
  none, some w675, some w86, some w7373, some w1948, some w5289, none, none, none, none, none, none,
  some w725, some w90, none, some w6954, none, none, none, none, none, none, none, some w781,
  some w113, some w10324, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w14630,
  some w611, some w8463, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6070, some w25105, none, none, none, none, none, none, none, none,
  none, some w3517
]
private def group21_pathWords52 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 434991899425, 0, 581519909665, 0,
  0, 0, 0, 251665994770, 298089816850, 371390157730, 434991899410, 0, 581519909650,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 371390157475, 434991899155, 0,
  581519909395, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700643308630, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700643038840, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23207715617, 27186993697, 31764095777, 36344994337,
  0, 0, 0, 0, 0, 18630611250, 23207715602, 27186991410, 31764095762,
  36344992050, 40926265650, 45507564562, 0, 0, 0, 18630611235, 23207715347, 27186991395,
  31764095507, 36344992035, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 0, 0, 43513312852, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36945610597, 41391572837, 43790206789, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 43513312342, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43790189927, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2269749779, 2557891603, 2844213539, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586973304,
  2736886904, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736867209
]⟩

private def group21_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18041414107663, group21_pathWords52, 3, [2, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group21_pathWords52.checked 18041414107663 = true from checked_of_cells (cells := group21_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, some w1228, none, some w132, some w70, none, none, none, none,
  some w26, some w2, some w1227, none, some w131, some w69, some w228, some w50, none, none, none, some w25,
  some w5603, none, some w921, some w255, some w227, some w56, none, none, none, none, some w27, none,
  none, none, none, some w461, none, none, none, none, none, some w31, none, none,
  some w650, some w19870, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w3445, none, none,
  none, none, none, none, none, none, some w47, some w6586, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, some w2147, some w320, some w4592,
  none, none, none, none, none, some w683, some w15, some w2146, some w328, some w5826, some w124, some w88,
  none, none, none, some w678, some w111, some w7870, some w1432, some w5553, some w123, some w93, none, none,
  none, none, some w563, some w82, none, none, none, some w1588, none, none, none, none,
  none, some w675, some w86, none, some w6153, some w1542, none, none, none, none, none, none,
  some w725, some w90, some w1873, some w5581, none, none, none, none, none, none, none, some w781,
  some w113, some w15370, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w611
]
private def group21_pathWords53 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 371385279265, 0, 508224447265, 581519909665, 0,
  0, 0, 0, 251665994770, 298089816850, 371385279250, 0, 508224447250, 581519909650,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 371385278995, 0, 508224446995,
  581519909395, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 700643051365, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700643296615, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700643038840, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 27787895585, 31764095777, 36344994337,
  0, 0, 0, 0, 0, 18630611250, 23211909906, 27787895570, 31764095762,
  36344992050, 40926265650, 45507564562, 0, 0, 0, 18630611235, 23211909651, 27787895315,
  31764095507, 36344992035, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 0, 0, 43513312852, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 0, 41373960037, 43789879141, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 41391573110, 43790206038, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43513300327, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2557891603
]⟩

private def group21_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18041430622735, group21_pathWords53, 3, [2, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group21_pathWords53.checked 18041430622735 = true from checked_of_cells (cells := group21_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, some w299, none, some w70, none, none, none, none,
  some w26, some w2, some w3702, some w298, some w19548, some w69, some w228, some w50, none, none, none, some w25,
  some w3864, some w1075, some w19547, some w255, some w227, some w56, none, none, none, none, some w27, none,
  some w699, none, none, some w461, none, none, none, none, none, some w31, none, none,
  none, some w825, none, none, none, none, none, none, some w34, none, some w813, some w32526,
  none, none, none, none, none, none, none, some w39, none, some w8083, none, none,
  none, none, none, none, none, none, some w47, some w6586, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, some w18343, some w320, some w4592,
  none, none, none, none, none, some w683, some w15, some w18342, some w328, some w5826, some w124, some w88,
  none, none, none, some w678, some w111, some w18341, some w1432, some w5553, some w123, some w93, none, none,
  none, none, some w563, some w986, some w3662, none, none, some w1588, none, none, none, none,
  none, some w675, some w86, none, none, some w1203, none, none, none, none, none, none,
  some w725, some w90, some w4811, some w11571, none, none, none, none, none, none, none, some w781,
  some w113, some w10324, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w8390, none, none,
  none, some w5511, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w25104
]
private def group21_pathWords54 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 444617827105, 0, 581519909665, 0,
  0, 0, 0, 251665994770, 298089816850, 371390157730, 444617827090, 508292240290, 581519909650,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 371390157475, 444617826835, 508292240035,
  581519909395, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 700643039350, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700638135655, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700643038840, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 27788614177, 31764095777, 36344994337,
  0, 0, 0, 0, 0, 18630611250, 23211909906, 27788611890, 31764095762,
  36344992050, 40926265650, 45507564562, 0, 0, 0, 18630611235, 23211909651, 27788611875,
  31764095507, 36344992035, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27256304148, 31768289812, 0, 0, 43513312852, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 0, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 41373948022, 43789883478, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43790189927, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1699324435, 0, 0, 0, 2844082467, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2736886870
]⟩

private def group21_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18041447399951, group21_pathWords54, 3, [2, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group21_pathWords54.checked 18041447399951 = true from checked_of_cells (cells := group21_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w823, none, some w431, some w70, some w110, some w13, none, none,
  none, some w2, none, none, none, some w69, none, some w12, none, none, none, some w25,
  none, none, none, some w255, none, none, none, none, none, none, some w77, none,
  some w72, none, none, some w419, none, none, none, none, none, some w66, none, some w931,
  none, some w154, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w1278, none, none,
  none, none, none, none, none, none, some w94, some w4654, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w1156, some w5812, some w320, some w1323,
  some w80, some w29301, none, none, some w183, some w121, some w1174, none, some w328, some w1333, some w85, some w204,
  none, none, none, some w158, some w6895, none, some w3279, some w2542, none, none, none, none,
  none, none, some w264, some w168, some w1481, some w266, none, some w1196, none, none, none, none,
  none, some w308, some w169, some w7903, some w1182, some w2128, none, none, none, none, none, none,
  some w336, some w174, none, some w2818, none, none, none, none, none, none, none, some w385,
  some w167, some w6507, none, none, none, none, none, none, none, none, some w455, some w29796,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4539, some w250, none, some w6877, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24380, none, some w25550, none, none, none, none, none, none,
  none, none, none, some w2739
]
private def group21_pathWords55 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361760323105, 0, 517983196705, 581519909665, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  581519909395, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517982987860, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 581466040645, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 700388297095, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696113190520, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 23211885345, 27792783905, 31764095777, 36344992545,
  40926266145, 43832079905, 0, 0, 14049315234, 18630611730, 23211885330, 0, 31764095762,
  36344992530, 40926266130, 45507564594, 0, 0, 0, 18630613539, 22708445715, 0,
  32367796755, 36344994339, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32366470740, 36946650708, 0, 45507551540, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36342240069, 40926057285, 45507552069, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 43506767990, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43507074407, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 45435922040,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985254177,
  2271560481, 0, 2838779425, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2302874215, 0, 2839745127,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838570616
]⟩

private def group21_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18042219153959, group21_pathWords55, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group21_pathWords55.checked 18042219153959 = true from checked_of_cells (cells := group21_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w10382, none, some w59, some w70, some w614, some w117, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, some w25,
  none, none, none, some w255, none, some w0, none, none, none, none, some w7, none,
  some w265, none, none, some w419, none, none, none, none, none, some w4, none, some w1326,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w2229, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1597, some w12876, some w1444, some w1323,
  some w79, some w41, none, none, some w17, some w121, some w1616, none, some w1465, some w1333, none, some w456,
  none, none, none, some w158, some w280, none, some w1432, some w2542, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1374, some w1143, none, some w165, none, none, none, none,
  none, some w191, some w21, some w9287, some w160, some w475, none, none, none, none, none, none,
  some w222, some w23, none, some w918, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w1999,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3262, none, some w1993, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6428
]
private def group21_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 363335137825, 0, 517983327265, 581519909665, 654820256305,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  581519909395, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517981943380, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690797125, 0, 581482752325, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 696110107015, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22708445985, 27792779825, 32367797025, 36344992545,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 22708445970, 0, 32367797010,
  36344992530, 0, 43914847554, 0, 0, 0, 18630613539, 23211885075, 0,
  31764095507, 36344994339, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32373880404, 36945606228, 0, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36343226949, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 45434877560,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2303025953, 0, 2839896865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839688824
]⟩

private def group21_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18042219155991, group21_pathWords56, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group21_pathWords56.checked 18042219155991 = true from checked_of_cells (cells := group21_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w937, none, some w4198, some w70, some w110, some w13, none, none,
  none, some w2, none, none, none, some w69, none, some w12, none, none, none, some w25,
  none, none, none, some w255, none, none, none, none, none, none, some w77, none,
  some w265, none, none, some w419, none, none, none, none, none, some w66, none, some w1326,
  none, some w1934, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w2229, none, none,
  none, none, none, none, none, none, some w94, some w4654, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w1156, some w5812, some w1444, some w1323,
  some w80, some w449, none, none, some w183, some w121, some w1174, none, some w1465, some w1333, some w85, some w204,
  none, none, none, some w158, some w111, none, some w1432, some w2542, none, none, none, none,
  none, none, some w264, some w168, some w1374, some w1143, none, some w1036, none, none, none, none,
  none, some w308, some w169, some w15176, none, some w11555, none, none, none, none, none, none,
  some w336, some w174, none, some w2818, none, none, none, none, none, none, none, some w385,
  some w167, some w6507, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4539, some w250, none, some w1993, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4973, none, some w2588, none, none, none, none, none, none,
  none, none, none, some w1595
]
private def group21_pathWords57 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390167585, 0, 517884754465, 581519909665, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  581519909395, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 581482752325, 0, 696110254405, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696110107015, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696113190520, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 23211885345, 27792783905, 32367797025, 36344992545,
  40926266145, 45507564593, 0, 0, 14049315234, 18630611730, 23211885330, 0, 32367797010,
  36344992530, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  31764095507, 36344994339, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373880404, 36945606228, 0, 43546867284, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36342769989, 0, 43543660869, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 43506767990, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43507074407, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985254177,
  2271560481, 0, 2839896865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309100391, 0, 2719171943,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2721339000
]⟩

private def group21_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18042219156007, group21_pathWords57, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group21_pathWords57.checked 18042219156007 = true from checked_of_cells (cells := group21_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w137, none, none, some w70, some w110, some w13, none, none,
  none, some w2, some w136, none, none, some w69, none, some w12, none, none, none, some w25,
  some w744, none, none, some w255, none, none, none, none, none, none, some w77, none,
  none, none, none, some w419, none, none, none, none, none, some w66, some w1405, none,
  none, some w5089, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w4654, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2071, some w2439, some w116, some w1156, some w5812, some w320, some w1323,
  some w80, some w1275, none, none, some w183, some w121, some w1174, none, some w328, some w1333, some w85, some w1349,
  none, none, none, some w1463, some w111, none, some w1432, some w10212, none, none, none, none,
  none, none, some w264, some w168, none, none, none, some w1036, none, none, none, none,
  none, some w308, some w169, some w4161, none, some w5856, none, none, none, none, none, none,
  some w1847, some w174, none, some w2818, none, none, none, none, none, none, none, some w1979,
  some w167, some w6507, none, none, none, none, none, none, none, none, some w2171, some w29011,
  none, none, none, none, none, none, none, none, none, some w2396, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, some w4122, some w9192, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w7278, some w14734, none, none, none, none, none, none, none, none,
  none, some w24982
]
private def group21_pathWords58 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 362514326305, 0, 0, 581519909665, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 581519909650,
  0, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  581519909395, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 0, 0, 696113460805, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696113190520, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157105, 14067210785, 18630611745, 23211885345, 27792783905, 31764095777, 36344992545,
  40926266145, 45507560225, 0, 0, 14049315234, 18630611730, 23211885330, 0, 31764095762,
  36344992530, 40926266130, 45507560210, 0, 0, 0, 18916942355, 23211909651, 0,
  31764095507, 36344275475, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 0, 0, 43546867284, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945605733, 0, 43546867269, 0, 0, 0,
  0, 0, 0, 32373871430, 36945605718, 0, 43506767990, 0, 0,
  0, 0, 0, 0, 0, 36945605735, 41373877607, 43507074407, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877880, 43507074680,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506755465, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 2557887265, 2844222513, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586003064,
  2719172216, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2721343369
]⟩

private def group21_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18042219160103, group21_pathWords58, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group21_pathWords58.checked 18042219160103 = true from checked_of_cells (cells := group21_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w937, some w797, none, some w70, some w110, some w13, none, none,
  none, some w2, none, none, none, some w69, none, some w12, none, none, none, some w25,
  none, none, none, some w255, none, none, none, none, none, none, some w77, none,
  none, some w97, none, none, none, none, none, none, none, some w66, none, none,
  none, some w1151, none, none, none, none, none, none, some w74, some w2309, none, some w758,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w3094, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w4133, some w4327, some w209, some w1156, some w5812, some w320, some w526,
  some w80, some w7988, none, none, some w183, some w51, some w1174, some w1550, some w328, some w903, some w85, some w204,
  none, none, none, some w158, some w111, some w3656, some w1432, some w3538, none, some w3688, none, none,
  none, none, some w264, some w168, none, some w407, some w343, none, none, none, none, none,
  none, some w308, some w169, some w3987, none, some w1100, none, none, none, none, none, none,
  some w336, some w174, some w1175, some w1875, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w3684, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w5210, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5776
]
private def group21_pathWords59 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390167585, 434926880545, 0, 581519909665, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  581519909395, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 696108287845, 0, 0, 0, 0,
  0, 0, 517981942870, 580378072150, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 700389414040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575190577, 15724799777, 18630613537, 23211885345, 27792783905, 31764095777, 36344969761,
  40926266145, 45438366257, 0, 0, 14049315234, 18630613554, 23211885330, 27182930034, 31764095762,
  36344994354, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27189080595,
  31764095507, 36848431635, 0, 45438366227, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36273629509, 0, 45507285829, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40921805910, 45507294294, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774338377, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737048865, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2267100246
]⟩

private def group21_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18041145475623, group21_pathWords59, 3, [0, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group21_pathWords59.checked 18041145475623 = true from checked_of_cells (cells := group21_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w937, some w84, none, some w70, some w110, some w13, none, none,
  none, some w2, none, some w83, none, some w69, none, some w12, none, none, none, some w25,
  none, some w322, none, some w255, none, none, none, none, none, none, some w77, none,
  none, none, none, some w419, none, none, none, none, none, some w66, none, some w967,
  none, some w1151, none, none, none, none, none, none, some w74, none, none, some w4039,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w4654, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w1156, some w1216, some w320, some w1323,
  some w80, some w449, none, none, some w183, some w121, some w1174, some w1232, some w328, some w1333, some w85, some w204,
  none, none, none, some w158, some w8478, some w1789, some w1432, some w2542, none, none, none, none,
  none, none, some w264, some w168, none, none, none, some w1036, none, none, none, none,
  none, some w308, some w169, some w3282, some w2299, some w6163, none, none, none, none, none, none,
  some w336, some w174, none, some w6165, none, none, none, none, none, none, none, some w385,
  some w167, some w6507, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, some w6409, some w1944, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4318, some w24949, none, none, none, none, none, none, none, none,
  none, some w9154
]
private def group21_pathWords60 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390167585, 434991899425, 0, 581519909665, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 581519909650,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  581519909395, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 591129692005, 0, 696108287845, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 696113460310, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696113190520, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 23211885345, 27186991905, 31764095777, 36344992545,
  40926266145, 45507564593, 0, 0, 14049315234, 18630611730, 23211885330, 27186991890, 31764095762,
  36344992530, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23207715347, 27186993699,
  31764095507, 36344994339, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 0, 0, 43546867284, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945741669, 41373878117, 43507091269, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 43546866774, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43507074407, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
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
  2719192184, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719172489
]⟩

private def group21_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18042219414055, group21_pathWords60, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group21_pathWords60.checked 18042219414055 = true from checked_of_cells (cells := group21_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w3075, some w166, some w3, none, none, none, some w70, none, some w2469, none, none,
  some w26, some w2, some w10385, none, some w1111, some w69, some w228, some w579, none, none, none, some w25,
  some w15534, none, some w1556, some w255, some w227, some w56, none, none, none, none, some w27, none,
  none, none, some w598, some w3329, none, none, none, none, none, some w31, none, none,
  none, some w32403, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w11755, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w6585, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w130, some w116, some w14, none, some w320, some w1323,
  none, some w2765, none, none, some w613, some w121, some w15, some w26843, some w328, some w1333, some w124, some w88,
  none, none, none, some w158, some w111, some w26842, some w1432, some w2542, some w123, some w93, none, none,
  none, none, some w656, some w82, none, none, some w6143, some w1009, none, none, none, none,
  none, some w773, some w86, none, some w1057, some w7986, none, none, none, none, none, none,
  some w832, some w90, none, some w19058, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w11549, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w8418, none, some w936, none, none, none, none, none, none,
  none, none, none, some w2529
]
private def group21_pathWords61 : PathTable 10 := ⟨#[
  0, 181353801025, 217592587585, 298089816865, 0, 0, 0, 581519909665, 0,
  696749876545, 0, 0, 251665994770, 298089816850, 371381803570, 0, 508217039410, 581519909650,
  654820250530, 702637560850, 0, 0, 0, 298089816595, 371381803555, 0, 508217039395,
  581519909395, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662265427540, 726689936980, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 696745297765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 696749475175, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700642190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 15729124673, 18630611745, 23211909921, 0, 31764095777, 36344992545,
  0, 43914847553, 0, 0, 15442793490, 18630611730, 23211909906, 27784419890, 31764095762,
  36344992530, 40926265650, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27784419875,
  31764095507, 36344994339, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 0, 39495169620, 43790136916, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 41391589221, 45418121061, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 0, 43546842198, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43512194377, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2301707623, 0, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2719241848
]⟩

private def group21_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18042221249039, group21_pathWords61, 3, [6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group21_pathWords61.checked 18042221249039 = true from checked_of_cells (cells := group21_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells62 : List (Option (WordWitness 10)) := [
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
  none, none, none, some w250, some w5219, some w1538, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w7806, some w24948, none, none, none, none, none, none, none, none,
  none, some w4124
]
private def group21_pathWords62 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 2555656737, 2844082977, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585867352,
  2719192152, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719171977
]⟩

private def group21_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18042252706343, group21_pathWords62, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group21_pathWords62.checked 18042252706343 = true from checked_of_cells (cells := group21_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, none, some w614, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w25,
  none, some w3078, none, none, none, some w0, none, none, none, none, some w7, some w3559,
  none, some w172, some w3197, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w209, some w14, some w26894, some w281, some w350,
  some w2504, some w141, none, none, some w436, some w51, some w15, some w3658, some w1413, some w360, some w15304, some w142,
  none, none, none, some w158, some w111, some w368, some w11380, some w1217, some w16, some w1251, none, none,
  none, none, some w73, some w3272, some w622, some w1284, some w162, some w1131, none, none, none, none,
  none, some w400, some w21, none, none, none, none, none, none, none, none, none,
  some w479, some w23, none, some w5860, none, none, none, none, none, none, none, some w662,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w711, some w37,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, some w5480, none,
  none, some w4749, none, none, none, some w2437, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1385, none, none,
  none, some w2166, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12643
]
private def group21_pathWords63 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 0, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 444690744595, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690813220,
  0, 581525188900, 654820063780, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630613537, 23211909921, 27792849441, 32373953569, 36345324321,
  40926263841, 45507564321, 0, 0, 15729124626, 18630613554, 23211909906, 27793175826, 32373937474,
  36345324306, 40926253986, 45507564306, 0, 0, 0, 18630613539, 23211909651, 27792851475,
  32373884179, 36345324051, 40926265875, 45507563811, 0, 0, 0, 0, 23211909924,
  27792847140, 31769375012, 36345324324, 40926261540, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 0, 43789949046, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983070289, 0, 0, 1737052961, 0,
  0, 0, 2844222769, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1737073171, 0, 0, 0, 2844222739, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2719324278
]⟩

private def group21_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18043292894039, group21_pathWords63, 3, [0, 2, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group21_pathWords63.checked 18043292894039 = true from checked_of_cells (cells := group21_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch69 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group21_seed0, group21_seed1, group21_seed2, group21_seed3, group21_seed4, group21_seed5, group21_seed6, group21_seed7, group21_seed8, group21_seed9, group21_seed10, group21_seed11, group21_seed12, group21_seed13, group21_seed14, group21_seed15, group21_seed16, group21_seed17, group21_seed18, group21_seed19, group21_seed20, group21_seed21, group21_seed22, group21_seed23, group21_seed24, group21_seed25, group21_seed26, group21_seed27, group21_seed28, group21_seed29, group21_seed30, group21_seed31, group21_seed32, group21_seed33, group21_seed34, group21_seed35, group21_seed36, group21_seed37, group21_seed38, group21_seed39, group21_seed40, group21_seed41, group21_seed42, group21_seed43, group21_seed44, group21_seed45, group21_seed46, group21_seed47, group21_seed48, group21_seed49, group21_seed50, group21_seed51, group21_seed52, group21_seed53, group21_seed54, group21_seed55, group21_seed56, group21_seed57, group21_seed58, group21_seed59, group21_seed60, group21_seed61, group21_seed62, group21_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group22_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w1631, none, none, some w110, some w13, none, none,
  none, some w2, none, some w1491, none, none, none, some w12, none, none, none, some w25,
  none, some w2005, none, none, none, none, none, none, none, none, some w77, some w11680,
  none, some w1092, some w2917, some w1781, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, some w1304,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w209, some w14, some w1025, some w4789, some w350,
  some w80, some w141, none, none, some w436, some w51, some w15, some w1043, some w4351, some w360, some w85, some w142,
  none, none, none, some w158, some w111, some w15042, some w5820, some w1217, some w7945, some w1251, none, none,
  none, none, some w264, some w168, some w1791, some w2600, some w3545, some w3550, none, none, none, none,
  none, some w400, some w169, none, none, none, none, none, none, none, none, none,
  some w479, some w174, none, some w5860, none, none, none, none, none, none, none, some w662,
  some w167, some w2450, none, none, none, none, none, none, none, none, some w711, some w161,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w5205, none, some w12525,
  none, none, none, some w1641, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4311, none, none, none, some w3139,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12643
]
private def group22_pathWords0 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444685629985, 0, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 444690810130, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 444690732355, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690732340,
  0, 581525184820, 654820059700, 728121020980, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 696108030070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630613537, 23211909921, 27792851745, 32368769569, 36345324321,
  40926266145, 45507564321, 0, 0, 15729124626, 18630613554, 23211909906, 27792851730, 32373949714,
  36345324306, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 27793170771,
  32373871939, 36345324051, 40926253731, 45507563811, 0, 0, 0, 0, 23211909684,
  27793170740, 31769370932, 36345324084, 40926253620, 45507563828, 0, 0, 0, 0,
  0, 27793175061, 32373871429, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36945605718, 0, 43789949046, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41373877607, 43506751879, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164413346, 0, 1737052946,
  0, 0, 0, 2844222738, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704599860, 0, 0, 0, 2844222772, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2719324278
]⟩

private def group22_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18043292894055, group22_pathWords0, 3, [1, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group22_pathWords0.checked 18043292894055 = true from checked_of_cells (cells := group22_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, some w730, some w3868, none, some w9447, some w228, some w50, none, none, none, some w25,
  some w1589, some w4022, none, some w15632, some w227, some w56, none, none, none, none, some w27, some w344,
  some w401, some w689, none, some w11761, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w436, some w7850, none, some w1689, none, none, none, some w88,
  none, none, none, some w8473, none, some w1583, none, none, none, some w93, none, none,
  none, none, none, some w82, none, none, none, some w19046, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5860, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2202, some w14492, none, some w312,
  none, none, none, some w1641, none, none, none, some w14493, none, some w1385, none, none,
  none, some w2166, none, none, none, none, none, some w3646, none, none, none, some w3521,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12643
]
private def group22_pathWords1 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 444685620130, 0, 581452536370,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361154255395, 444685619875, 0,
  581452536355, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  517983049300, 581525189140, 0, 700640102740, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15729124626, 18681913650, 0, 27792851250, 0,
  0, 0, 45507564562, 0, 0, 0, 18681913635, 0, 27792851235,
  0, 0, 0, 45507564563, 0, 0, 0, 0, 0,
  27793175060, 0, 0, 0, 43510106452, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 43789949046, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070226, 1167619602, 0, 1737073426,
  0, 0, 0, 2844222738, 0, 0, 0, 1167619603, 0,
  1737073171, 0, 0, 0, 2844222739, 0, 0, 0, 0,
  0, 1704604180, 0, 0, 0, 2844222740, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2719324278
]⟩

private def group22_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18043292894799, group22_pathWords1, 2, [1, 2, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group22_pathWords1.checked 18043292894799 = true from checked_of_cells (cells := group22_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w974, some w6547, some w59, some w4029, some w614, some w4435, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w265, some w172, none, some w6220, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w2928, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4559, some w5517, some w2665, some w14, some w1233, some w7336, some w350,
  some w79, some w41, none, none, some w17, some w2878, some w15, none, some w254, some w360, none, some w6521,
  none, none, none, some w158, some w111, some w368, some w2674, some w1217, some w16, some w92, none, none,
  none, none, some w5527, some w22, some w5259, some w1284, none, some w165, none, none, none, none,
  none, some w87, some w21, some w7905, some w160, some w475, none, none, none, none, none, none,
  some w4584, some w23, none, some w1377, none, none, none, none, none, none, none, some w5019,
  some w35, some w4386, none, none, none, none, none, none, none, none, some w5279, some w6182,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17556, some w2017, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4319, some w427, none, none, none, none, none, none, none, none,
  none, some w4549
]
private def group22_pathWords2 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361491887665, 444685625905, 517983327265, 581492626465, 654820256305,
  701816722465, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517981943380, 581525188900, 0, 696110254420, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727260935800, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9757554225, 14621955105, 18681914145, 23211909921, 27792851505, 31736812577, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18681914130, 23211909906, 0, 32373957954,
  36345324306, 0, 43863545154, 0, 0, 0, 18630613539, 23211909651, 27792851475,
  32373884259, 36345324051, 40926265875, 45507564579, 0, 0, 0, 0, 24032719140,
  27793174820, 32368898340, 36345324324, 0, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36342672021, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32368763190, 36946650198, 0, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36863873895, 41390589287, 45453808487, 0,
  0, 0, 0, 0, 0, 0, 0, 40066168440, 45453817464,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2304129569, 2587251745, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585867896,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719180681
]⟩

private def group22_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18043292897815, group22_pathWords2, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group22_pathWords2.checked 18043292897815 = true from checked_of_cells (cells := group22_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w704, some w1631, none, some w6559, some w110, some w13, none, none,
  none, some w2, none, some w1491, none, none, none, some w12, none, none, none, some w25,
  none, some w2005, none, none, none, none, none, none, none, none, some w77, some w11679,
  some w8037, some w1092, some w2917, some w1781, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w8036, none, none, some w1304,
  none, none, none, none, none, none, none, some w8054, none, none, none, none,
  none, none, none, none, none, none, some w8071, none, none, none, none, none,
  none, none, none, none, none, some w8081, none, none, none, none, none, none,
  none, none, none, none, none, some w971, none, some w2665, none, some w1025, none, none,
  none, some w449, none, none, none, some w2878, none, some w1043, none, none, none, some w29337,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w168, none, none, none, some w3550, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5860, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w5479, none, some w9965,
  none, some w149, none, none, none, some w244, none, none, none, some w17268, none, some w312,
  none, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4311, none, none, none, some w17807,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12643
]
private def group22_pathWords3 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361691126305, 444685629985, 0, 581486090785, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 444690810130, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 444690732355, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444685429300,
  517981951540, 581525184820, 654820059700, 728121020980, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981951030, 0, 0, 696108030070, 0, 0, 0,
  0, 0, 0, 0, 591129822055, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661984130680, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696141440905,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 0, 18681914145, 0, 27792851745, 0, 0,
  0, 45507564593, 0, 0, 0, 18681914130, 0, 27792851730, 0,
  0, 0, 43863545106, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793170740, 0, 0, 0, 45507563828, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 43789949046, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714634801, 0, 1130732065, 0, 1737073441, 0,
  0, 0, 2844222241, 0, 0, 0, 1167619634, 0, 1737073426,
  0, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704599860, 0, 0, 0, 2741471572, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2719324278
]⟩

private def group22_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18043292897895, group22_pathWords3, 2, [0, 1, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group22_pathWords3.checked 18043292897895 = true from checked_of_cells (cells := group22_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w704, some w989, none, some w6559, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w109,
  some w265, some w1092, none, some w1113, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, some w1304,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w2665, some w14, some w1025, some w1644, some w350,
  some w80, some w19118, none, none, some w183, some w2878, some w15, some w1043, none, some w360, some w85, some w204,
  none, none, none, some w158, some w111, some w3273, none, some w1217, none, some w176, none, none,
  none, none, some w264, some w18353, some w1791, some w2600, some w1554, some w2175, none, none, none, none,
  none, some w146, some w169, some w7905, none, some w897, none, none, none, none, none, none,
  some w10189, some w174, none, some w3170, none, none, none, none, none, none, none, some w11442,
  some w167, some w2450, none, none, none, none, none, none, none, none, some w11508, some w15459,
  none, none, none, none, none, none, none, none, none, some w11561, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9965,
  none, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w17807
]
private def group22_pathWords4 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361691126305, 444690810145, 0, 581486090785, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690797140,
  517981943380, 581525184820, 0, 728121024820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 696108030070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18681914145, 23211909921, 27792851745, 32373949729, 36345324321,
  40926266145, 43863545121, 0, 0, 14049315234, 18681914130, 23211909906, 27792851730, 0,
  36345324306, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27793171779,
  0, 36345324051, 0, 45507564051, 0, 0, 0, 0, 23211909684,
  27792843060, 31769370932, 36345324084, 40926257460, 45507564084, 0, 0, 0, 0,
  0, 27793174821, 32373871429, 36342672021, 0, 45507555621, 0, 0, 0,
  0, 0, 0, 32373888054, 36945605718, 0, 43774220406, 0, 0,
  0, 0, 0, 0, 0, 36945871719, 41373877607, 43506751879, 0,
  0, 0, 0, 0, 0, 0, 0, 41378133624, 45451654776,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43574847369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1130732065, 0, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2741471572
]⟩

private def group22_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18043292897959, group22_pathWords4, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group22_pathWords4.checked 18043292897959 = true from checked_of_cells (cells := group22_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w704, some w1631, none, some w6559, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  some w265, some w1092, none, some w6220, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, some w1304,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w2665, some w14, some w1025, some w4789, some w350,
  some w80, some w141, none, none, some w183, some w2878, some w15, some w1043, none, some w360, some w85, some w142,
  none, none, none, some w158, some w111, none, none, some w1217, none, none, none, none,
  none, none, some w264, some w168, some w1791, some w2600, none, some w11556, none, none, none, none,
  none, some w752, some w169, some w7905, none, some w9366, none, none, none, none, none, none,
  some w862, some w174, none, some w10309, none, none, none, none, none, none, none, some w1053,
  some w167, some w2450, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9965,
  none, some w4749, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4311, none, none, none, some w3139,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17745
]
private def group22_pathWords5 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361691126305, 444685629985, 0, 581486090785, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  517981943380, 581525184820, 0, 696110254420, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 696108030070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18681914145, 23211909921, 27792851745, 32368769569, 36345324321,
  40926266145, 45507564321, 0, 0, 14049315234, 18681914130, 23211909906, 27792851730, 0,
  36345324306, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 36345324051, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 31769370932, 36345324084, 0, 43543660884, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 36342672021, 0, 43506890901, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 0, 43506833526, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 43506751879, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1130732065, 0, 1737052961, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704599860, 0, 0, 0, 2844222772, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2721421430
]⟩

private def group22_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18043292898087, group22_pathWords5, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group22_pathWords5.checked 18043292898087 = true from checked_of_cells (cells := group22_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w823, some w1631, some w431, some w31385, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w72, some w1092, none, some w3730, none, none, none, none, none, some w66, none, none,
  none, some w154, none, none, none, none, none, none, some w74, none, none, some w1304,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w13485, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w12760, some w12765, some w1501, some w14, some w1025, some w4789, some w350,
  some w80, some w449, none, none, some w183, some w51, some w15, some w1043, some w1387, some w360, some w85, some w204,
  none, none, none, some w3387, some w111, none, some w2290, some w1217, none, some w29099, none, none,
  none, none, some w18231, some w168, some w18488, some w2600, none, some w1196, none, none, none, none,
  none, some w308, some w169, some w5013, some w1182, some w2128, none, none, none, none, none, none,
  some w12941, some w174, none, some w3169, none, none, none, none, none, none, none, some w13017,
  some w167, some w13226, none, none, none, none, none, none, none, none, some w13076, some w15463,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, some w5501, some w1815, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1966, some w1595, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group22_pathWords6 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361760323105, 444685629985, 517983196705, 581475849265, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517982987860, 581525184820, 0, 700388444500, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 696108030070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 727261980280, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10326987825, 14052521505, 18162939425, 23211909921, 27792851745, 32368769569, 36345324321,
  40926266145, 45507564593, 0, 0, 14049315234, 18630613554, 23211909906, 27792851730, 32373949794,
  36345324306, 40926266130, 45507564594, 0, 0, 0, 18681913875, 23211909651, 0,
  32373892419, 36345324051, 0, 43595109699, 0, 0, 0, 0, 24032715060,
  27793170740, 32368894260, 36345324084, 0, 45507551540, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36341627541, 40926057285, 45507552069, 0, 0, 0,
  0, 0, 0, 32368767270, 36945605718, 0, 43541436534, 0, 0,
  0, 0, 0, 0, 0, 36863939175, 41373877607, 45453873767, 0,
  0, 0, 0, 0, 0, 0, 0, 40067212920, 45453878904,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 2587121185, 2844222001, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586912376,
  2721339000, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group22_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18043292895783, group22_pathWords6, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group22_pathWords6.checked 18043292895783 = true from checked_of_cells (cells := group22_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w845, none, none, some w228, some w50, none, none, none, some w25,
  none, some w1527, none, none, some w227, some w56, none, none, none, none, some w27, some w344,
  none, some w689, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, some w350,
  none, none, none, none, some w436, some w14899, some w15, some w1689, some w10187, some w360, some w124, some w88,
  none, none, none, some w14898, some w111, some w1583, some w11375, some w1217, some w123, some w93, none, none,
  none, none, some w563, some w82, some w1332, some w5554, some w928, some w13178, none, none, none, none,
  none, some w400, some w86, some w958, none, none, none, none, none, none, none, none,
  some w479, some w90, none, some w9383, none, none, none, none, none, none, none, some w662,
  some w113, some w2172, none, none, none, none, none, none, none, none, some w711, some w114,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14471, some w17266, none, none,
  none, none, none, none, none, none, none, some w17265
]
private def group22_pathWords7 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434890119730, 0, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 434890119715, 0,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 581525189140, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 36345324321,
  0, 0, 0, 0, 15729124626, 17572403762, 23211909906, 27792851250, 32368759714,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 17572403747, 23211909651, 27792851235,
  32368759459, 36345324051, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 31769375252, 36345324052, 41391584852, 43790076244, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36946712421, 0, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 0, 43790076246, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 43789867399, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 982869778, 1167618354, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1167618339
]⟩

private def group22_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18043292926543, group22_pathWords7, 3, [1, 2, 3]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group22_pathWords7.checked 18043292926543 = true from checked_of_cells (cells := group22_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, some w730, some w845, none, some w9447, some w228, some w50, none, none, none, some w25,
  some w1589, some w1527, none, some w15632, some w227, some w56, none, none, none, none, some w27, none,
  some w401, some w689, none, some w11761, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, some w350,
  none, none, none, none, none, some w7850, some w15, some w1689, some w10165, some w360, some w124, some w88,
  none, none, none, some w8473, some w111, some w1583, some w18414, some w1217, some w123, some w93, none, none,
  none, none, some w563, some w82, some w1332, some w5554, some w928, some w13178, none, none, none, none,
  none, some w675, some w86, some w958, none, some w15393, none, none, none, none, none, none,
  some w725, some w90, none, some w9383, none, none, none, none, none, none, none, some w781,
  some w113, some w2172, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14493, none, none, none, none,
  none, some w5513, none, none, none, none, none, none, none, none, none, some w25735
]
private def group22_pathWords8 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 434890119730, 0, 581452536370,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361154255395, 434890119715, 0,
  581452536355, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 581525189140, 0, 700640102740, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 36345324321,
  0, 0, 0, 0, 0, 18681913650, 23211909906, 27792851250, 31696722482,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 18681913635, 23211909651, 27792851235,
  31696722467, 36345324051, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 31769375252, 36345324052, 41391584852, 43790076244, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36946712421, 0, 43790006421, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 43790076246, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43789867399, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1167619603, 0,
  0, 0, 0, 0, 2844221731, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844202580
]⟩

private def group22_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18043292927503, group22_pathWords8, 3, [2, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group22_pathWords8.checked 18043292927503 = true from checked_of_cells (cells := group22_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1981, none, some w107, some w614, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w172, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w11280, some w14, some w6111, some w12940, some w350,
  some w418, some w41, none, none, some w17, some w51, some w15, none, none, some w360, none, none,
  none, none, none, some w158, some w111, some w368, none, some w1217, some w16, some w176, none, none,
  none, none, some w73, some w3392, some w622, some w2812, some w1226, some w2901, none, none, none, none,
  none, some w146, some w21, some w1218, none, some w189, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w200,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w234, some w2681,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3507,
  none, none, none, some w4543, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w8419
]
private def group22_pathWords9 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434910103345, 0, 591152960545, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18681903649, 23211909921, 27710280737, 32368765489, 36345324321,
  41397146657, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36345324306, 0, 0, 0, 0, 0, 18630613539, 23211909651, 27792851475,
  0, 36345324051, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27271835940, 31769375012, 36866306340, 41373890132, 45456240932, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36945606501, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45453808504,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1167618849, 0, 0, 0,
  2304144161, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2304144164
]⟩

private def group22_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18043293024919, group22_pathWords9, 3, [0, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group22_pathWords9.checked 18043293024919 = true from checked_of_cells (cells := group22_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w989, none, none, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w109,
  none, some w1092, none, some w1113, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, some w1304,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w11280, some w14, some w1025, some w1644, some w350,
  some w80, some w7996, none, none, some w183, some w51, some w15, some w1043, none, some w360, some w85, some w204,
  none, none, none, some w158, some w111, some w3273, none, some w1217, none, some w176, none, none,
  none, none, some w264, some w18353, some w1791, some w2600, some w1554, some w2175, none, none, none, none,
  none, some w146, some w169, some w1218, none, none, none, none, none, none, none, none,
  some w159, some w174, none, some w1003, none, none, none, none, none, none, none, some w200,
  some w167, some w2450, none, none, none, none, none, none, none, none, some w234, some w161,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3507,
  none, some w6047, none, none, none, some w3266, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4311, none, none, none, some w25021,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2144
]
private def group22_pathWords10 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690810145, 0, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690797140,
  0, 581525184820, 0, 728121024820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 696108030070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18681903649, 23211909921, 27792851745, 32373949729, 36345324321,
  40926266145, 45507364129, 0, 0, 14049315234, 18630613554, 23211909906, 27792851730, 0,
  36345324306, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27793171779,
  0, 36345324051, 0, 45507564051, 0, 0, 0, 0, 23211909684,
  27792843060, 31769370932, 36345324084, 40926257460, 45507564084, 0, 0, 0, 0,
  0, 27793174821, 32373871429, 36945606501, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36945605718, 0, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41373877607, 43506751879, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1167618849, 0, 1704489761, 0,
  0, 0, 2841015073, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704599860, 0, 0, 0, 2723776308, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209750
]⟩

private def group22_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18043293024935, group22_pathWords10, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group22_pathWords10.checked 18043293024935 = true from checked_of_cells (cells := group22_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w107, some w614, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w490,
  none, some w172, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w11280, some w14, some w6111, some w281, some w350,
  some w418, some w141, none, none, some w17, some w51, some w15, some w373, none, some w360, none, some w142,
  none, none, none, some w158, some w111, some w368, none, some w1217, some w16, some w92, none, none,
  none, none, some w73, some w3272, some w622, some w2812, some w162, some w2901, none, none, none, none,
  none, some w752, some w21, some w1218, none, some w189, none, none, none, none, none, none,
  some w862, some w23, some w181, some w523, none, none, none, none, none, none, none, some w1053,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w1129, some w2681,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3507,
  none, some w4749, none, none, none, some w3266, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1684, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17748
]
private def group22_pathWords11 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 591152960545, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690731860,
  0, 581525188900, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18681903649, 23211909921, 27710280737, 32373953569, 36345324321,
  41397146657, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 0,
  36345324306, 0, 45507564306, 0, 0, 0, 18630613539, 23211909651, 27792851475,
  0, 36345324051, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27792847140, 31769375012, 36866306340, 40926261540, 45456240932, 0, 0, 0, 0,
  0, 27793170741, 32373936709, 36945606501, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373871446, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 45453808504,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1167618849, 0, 1737052961, 0,
  0, 0, 2841015073, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704603940, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2721548630
]⟩

private def group22_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18043293025047, group22_pathWords11, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 43
  validPaths := (show group22_pathWords11.checked 18043293025047 = true from checked_of_cells (cells := group22_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w6547, none, some w1125, some w614, some w11, none, none,
  none, some w2, none, none, none, some w745, none, none, none, none, none, some w25,
  none, some w4021, none, some w3716, none, some w0, none, none, none, none, some w7, some w30623,
  none, some w172, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w31538, some w4421, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w26042, some w209, none, some w1233, none, some w350,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w26137, none, some w368, none, some w1217, none, none, none, none,
  none, none, none, some w22, none, some w11434, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w23, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w12454, some w23498,
  none, some w149, none, some w24303, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12463, none, some w1385, none, some w1223,
  none, none, none, none, none, none, none, some w1684, none, some w24399, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2658
]
private def group22_pathWords12 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444685625905, 0, 591147587185, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 0, 0, 0, 0, 298089816595, 0, 434910103315, 0,
  591132976915, 0, 728121033235, 0, 0, 0, 0, 371390558500, 436349254180,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 589822570870, 654734664790, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15607371889, 18630613537, 0, 27792851505, 0, 36345324321,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 17894303507, 0, 27792851475,
  0, 36345324051, 0, 0, 0, 0, 0, 0, 0,
  27793174820, 0, 36866298660, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 975459953, 1118393969, 0, 1737073441, 0,
  2271582753, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1118406419, 0,
  1737073171, 0, 2271560211, 0, 0, 0, 0, 0, 0,
  0, 1704603940, 0, 2304143652, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2266178646
]⟩

private def group22_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18043292926487, group22_pathWords12, 2, [0, 2, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group22_pathWords12.checked 18043292926487 = true from checked_of_cells (cells := group22_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w24, some w1, some w3, some w78, some w1606, none, some w1392, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w172, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w414, some w274, some w14, some w1025, some w3398, some w350,
  some w80, some w973, none, none, some w17, some w273, some w15, some w1043, none, some w360, some w85, some w993,
  none, none, none, some w1052, some w111, some w368, none, some w1217, some w16, some w333, none, none,
  none, none, some w432, some w3975, some w622, some w4591, none, none, none, none, none, none,
  none, some w87, some w21, none, none, none, none, none, none, none, none, none,
  some w96, some w23, some w1250, some w1377, none, none, none, none, none, none, none, some w286,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4305,
  none, some w5770, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1684, none, some w11120, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140
]
private def group22_pathWords13 : PathTable 10 := ⟨#[
  0, 182946518065, 251665994785, 298089816865, 371390559265, 435815068705, 0, 581525189665, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 15729120289, 18648507169, 23211909921, 27792851745, 31769375777, 36345324321,
  40926266145, 45507494689, 0, 0, 15729124674, 18648507154, 23211909906, 27792851730, 0,
  36345324306, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27792851475,
  0, 36345324051, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27742843172, 31769375012, 36332777764, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390589302, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1165531681, 0, 1733927713, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704603940, 0, 2270798628, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262
]⟩

private def group22_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18043293418039, group22_pathWords13, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group22_pathWords13.checked 18043293418039 = true from checked_of_cells (cells := group22_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w10377, some w704, some w8670, none, some w6559, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w1162,
  some w265, some w1092, none, some w6220, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1245, none, some w1304,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w1899, some w2665, some w1282, some w1025, some w11352, some w5014,
  some w80, some w973, none, none, some w183, some w2878, some w4329, some w1043, none, some w12986, some w85, some w993,
  none, none, none, some w1052, some w111, some w1121, none, some w1217, none, none, none, none,
  none, none, some w1599, some w8492, some w1791, some w9284, some w11499, some w11556, none, none, none, none,
  none, some w308, some w169, some w8549, none, some w9366, none, none, none, none, none, none,
  some w336, some w27708, some w2762, some w3169, none, none, none, none, none, none, none, some w1521,
  some w167, some w2450, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1822, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9965,
  none, some w23801, none, none, none, some w17909, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4311, none, none, none, some w25748,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17963
]
private def group22_pathWords14 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 289465211425, 361691126305, 426367293985, 0, 581486090785, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  517981943380, 581525184820, 0, 696110254420, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 0, 696108030070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 14050433569, 18681914145, 23211909681, 27792851745, 31730276897, 36345324081,
  40926266145, 45507494689, 0, 0, 14049315234, 18681914130, 22605695394, 27792851730, 0,
  36342880674, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  0, 36345324051, 0, 0, 0, 0, 0, 0, 23498203444,
  27742839092, 31769370932, 36332773684, 41373886292, 43543660884, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945606261, 0, 43506890901, 0, 0, 0,
  0, 0, 0, 32373879894, 36332773686, 41373877622, 43541436534, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 43506751879, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1130732065, 0, 1665505825, 0,
  0, 0, 2841076513, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704599860, 0, 0, 0, 2844218932, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844218422
]⟩

private def group22_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17768415515175, group22_pathWords14, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group22_pathWords14.checked 17768415515175 = true from checked_of_cells (cells := group22_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1981, none, some w107, some w614, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w172, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w12940, some w350,
  some w418, some w41, none, none, some w17, some w273, some w15, some w303, none, some w360, none, none,
  none, none, none, some w1052, some w111, some w368, none, some w1217, some w16, some w333, none, none,
  none, none, some w432, some w3392, some w622, some w2812, some w1226, some w2901, none, none, none, none,
  none, some w87, some w21, some w1218, none, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w286,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w355, some w2681,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3507,
  none, some w6047, none, some w4543, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1684, none, some w14653, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372
]
private def group22_pathWords15 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434910103345, 0, 591152960545, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 32368765489, 36345324321,
  41397146657, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  36345324306, 0, 0, 0, 0, 0, 18648506899, 23211909651, 27792851475,
  0, 36345324051, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27271835940, 31769375012, 36866306340, 41373890132, 45456240932, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36945606501, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45453808504,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1167618849, 0, 1704489761, 0,
  2304144161, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704603940, 0, 2304192804, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726
]⟩

private def group22_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18043293549079, group22_pathWords15, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 43
  validPaths := (show group22_pathWords15.checked 18043293549079 = true from checked_of_cells (cells := group22_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w1631, none, none, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w1162,
  none, some w1092, none, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1245, none, some w1304,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w1899, some w274, some w14, some w1025, some w4789, some w350,
  some w80, some w973, none, none, some w183, some w273, some w15, some w1043, none, some w360, some w85, some w993,
  none, none, none, some w1052, some w111, some w1121, none, some w1217, none, none, none, none,
  none, none, some w1599, some w8492, some w1791, some w9284, some w1226, some w11547, none, none, none, none,
  none, some w308, some w169, some w1218, none, none, none, none, none, none, none, none,
  some w336, some w174, some w2762, some w9367, none, none, none, none, none, none, none, some w1521,
  some w167, some w2450, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1822, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3507,
  none, some w6047, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4311
]
private def group22_pathWords16 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444685629985, 0, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 581525184820, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 0, 696108030070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 14050433569, 18648507169, 23211909921, 27792851745, 32368769569, 36345324321,
  40926266145, 45507494689, 0, 0, 14049315234, 18648507154, 23211909906, 27792851730, 0,
  36345324306, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  0, 36345324051, 0, 0, 0, 0, 0, 0, 23498203444,
  27742839092, 31769370932, 36332773684, 41373890132, 43506960724, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945606501, 0, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373877622, 43506960726, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 43506751879, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1167618849, 0, 1704489761, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704599860
]⟩

private def group22_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18043293549095, group22_pathWords16, 3, [0, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group22_pathWords16.checked 18043293549095 = true from checked_of_cells (cells := group22_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, some w730, some w9431, some w1111, some w9447, none, some w50, none, none, none, none,
  none, none, none, none, none, some w56, none, none, none, none, some w27, some w8673,
  some w401, some w689, some w598, some w11761, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w9194, some w130, some w139, some w14, none, none, some w350,
  none, none, none, none, some w7306, some w7850, some w15, some w1689, some w10165, some w360, some w124, some w88,
  none, none, none, some w8473, some w5242, some w1583, some w4781, some w27724, some w123, some w93, none, none,
  none, none, some w201, some w82, some w1332, some w3988, some w2986, some w1009, none, none, none, none,
  none, some w239, some w86, some w15169, some w1057, some w15393, none, none, none, none, none, none,
  some w232, some w90, none, some w4380, none, none, none, none, none, none, none, some w268,
  some w113, some w11574, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w7975, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14492, none, none,
  none, none, none, some w12714, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w12715
]
private def group22_pathWords17 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 444550453810, 508217039410, 581452536370,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444548229460,
  517983049300, 581525189140, 662265427540, 700640102740, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9572804481, 15729124673, 18630613553, 23211909921, 0, 0, 36345324321,
  0, 0, 0, 0, 15725918226, 18681913650, 23211909906, 27792851250, 31696722482,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 18681913635, 22572140963, 27792851235,
  31763564963, 36340783523, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 31769375252, 36345324308, 41390995028, 43790136916, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36340644501, 41391589221, 43790006421, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 43776317558, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43790144871, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43790136921, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1167619602, 0, 0,
  0, 0, 0, 2841016338, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2841016340
]⟩

private def group22_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905856038415, group22_pathWords17, 3, [1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group22_pathWords17.checked 17905856038415 = true from checked_of_cells (cells := group22_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w9431, some w1111, none, some w228, some w50, none, none, none, some w25,
  none, some w19487, some w1556, none, some w227, some w56, none, none, none, none, some w27, some w15561,
  none, some w689, some w598, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, some w350,
  none, none, none, none, some w7306, some w14899, some w15, some w1689, some w15091, some w360, some w124, some w88,
  none, none, none, some w14898, some w111, some w1583, some w18463, some w1217, some w123, some w93, none, none,
  none, none, some w563, some w82, some w1332, some w5554, some w928, some w1009, none, none, none, none,
  none, some w675, some w86, some w958, some w1057, none, none, none, none, none, none, none,
  some w725, some w90, none, some w9383, none, none, none, none, none, none, none, some w781,
  some w113, some w11574, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w7975, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14471, none, none, none,
  some w9121, none, none, none, none, none, none, none, none, none, some w11103
]
private def group22_pathWords18 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444550453810, 508217039410, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 444550453795, 508217039395,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444549212500,
  0, 581525189140, 662265427540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 36345324321,
  0, 0, 0, 0, 15725918226, 17572403762, 23211909906, 27792851250, 32233593394,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 17572403747, 23211909651, 27792851235,
  32233593379, 36345324051, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 31769375252, 36345324052, 41391584852, 43790136916, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36946712421, 41391589221, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 43790076246, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43790144871, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43790136921, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 982869778, 0, 0, 0,
  1985585938, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1985585683
]⟩

private def group22_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18043295023631, group22_pathWords18, 3, [1, 2, 6]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group22_pathWords18.checked 18043295023631 = true from checked_of_cells (cells := group22_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2223, some w1363, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w7449,
  none, some w172, some w215, some w2056, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w2231,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w7841, some w7303, some w1318, some w14, some w1233, some w5257, some w350,
  some w18826, some w2302, none, none, some w17, some w51, some w15, some w6457, none, some w360, some w267, some w2397,
  none, none, none, some w158, some w111, some w368, some w2671, some w1217, some w16, some w92, none, none,
  none, none, some w73, some w22, some w3532, some w1284, some w3285, some w4624, none, none, none, none,
  none, some w87, some w21, none, some w1160, none, none, none, none, none, none, none,
  some w96, some w23, some w4172, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w7965, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w10026, some w5506, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14677, some w6865,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w24996
]
private def group22_pathWords19 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444590543905, 508218218545, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444580669780,
  0, 581525188900, 661982312020, 727300190500, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 727260936310, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11430950961, 15156484641, 18630588961, 23211909921, 27792851505, 32273683489, 36345324321,
  40105425441, 45456261921, 0, 0, 15729124674, 18630613554, 23211909906, 27786908994, 0,
  36345324306, 41398265154, 45456261906, 0, 0, 0, 18630613539, 23211909651, 27792851475,
  31763638659, 36345324051, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 31769243940, 36345324324, 40105423140, 45456261924, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41373894501, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40066168950, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507021401, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2506588961, 2743686177, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2506588964, 2721609300, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2721609305
]⟩

private def group22_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18043301282327, group22_pathWords19, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group22_pathWords19.checked 18043301282327 = true from checked_of_cells (cells := group22_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w8663, some w704, some w8674, some w853, some w6559, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w7449,
  some w265, some w1092, some w215, some w6220, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, some w1304,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w7841, some w7303, some w2665, some w1282, some w1025, some w11352, some w5014,
  some w80, some w2302, none, none, some w183, some w2878, some w4329, some w1043, some w1871, some w12986, some w85, some w2397,
  none, none, none, some w158, some w111, none, none, some w1217, none, none, none, none,
  none, none, some w264, some w168, some w1791, some w2600, some w1587, some w1130, none, none, none, none,
  none, some w308, some w169, some w7905, some w1160, some w9366, none, none, none, none, none, none,
  some w336, some w174, none, some w3169, none, none, none, none, none, none, none, some w385,
  some w167, some w9368, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w7965, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w10088
]
private def group22_pathWords20 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 290034391585, 361691126305, 444584008225, 508219136545, 581486090785, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444580669780,
  517981943380, 581525184820, 661982312020, 696110254420, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 696108030070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11430950961, 15156484641, 18681914145, 23211909681, 27792851745, 31730276897, 36345324081,
  40926266145, 45456261921, 0, 0, 14049315234, 18681914130, 22605695394, 27792851730, 31763696034,
  36342880674, 40926266130, 45456261906, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 36345324051, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 31769370932, 36345324084, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36342672021, 41373894501, 43506890901, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 43541436534, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43507029351, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507021401, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2841016372
]⟩

private def group22_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17768423379495, group22_pathWords20, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group22_pathWords20.checked 17768423379495 = true from checked_of_cells (cells := group22_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w8663, none, some w8674, some w853, some w15646, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w7449,
  none, some w1092, some w215, some w814, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, some w758,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w7841, some w7303, some w26149, some w1282, some w1025, some w12925, some w5014,
  some w80, some w2302, none, none, some w183, some w12781, none, some w1043, some w1871, none, some w85, some w2397,
  none, none, none, some w158, some w111, none, none, some w1217, none, none, none, none,
  none, none, some w264, some w12860, some w1791, some w13018, some w1766, some w8622, none, none, none, none,
  none, some w308, some w169, none, some w1160, some w1100, none, none, none, none, none, none,
  some w336, some w174, some w1175, some w1875, none, none, none, none, none, none, none, some w385,
  some w167, some w9368, none, none, none, none, none, none, none, none, some w5848, some w13227,
  none, none, none, none, none, none, none, none, none, some w7965, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, some w23824, none, none, none, some w17908, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4311, none, none, none, some w3817,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17758
]
private def group22_pathWords21 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 290034391585, 0, 444584008225, 508219136545, 591136183345, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444580669780,
  0, 581525184820, 661982312020, 728048498260, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11430950961, 15156484641, 18129184545, 23211909681, 27792851745, 32267147809, 36345324081,
  40926266145, 45456261921, 0, 0, 14049315234, 18127149474, 0, 27792851730, 31763696034,
  0, 40926266130, 45456261906, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 36345324051, 0, 0, 0, 0, 0, 0, 23211909684,
  27271831860, 31769370932, 36866302260, 40853730900, 45456236852, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 41373894501, 45507285829, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40921805910, 45507294294, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43507029351, 0,
  0, 0, 0, 0, 0, 0, 0, 41380369464, 45456236856,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507021401, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 1698924321, 0,
  0, 0, 2841014833, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704599860, 0, 0, 0, 2844205364, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2725786710
]⟩

private def group22_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17768423440935, group22_pathWords21, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group22_pathWords21.checked 17768423440935 = true from checked_of_cells (cells := group22_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w8663, none, some w8674, some w853, none, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w1162,
  none, some w1092, some w215, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1245, none, some w1304,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w7303, some w26147, some w1282, some w1025, some w12925, some w5014,
  some w80, some w973, none, none, some w183, some w12781, none, some w1043, some w1871, none, some w85, some w993,
  none, none, none, some w1052, some w111, some w1121, none, some w1217, none, none, none, none,
  none, none, some w1599, some w8492, some w1791, some w9284, some w1587, some w1130, none, none, none, none,
  none, some w308, some w169, none, some w1160, none, none, none, none, none, none, none,
  some w336, some w174, some w7950, some w29008, none, none, none, none, none, none, none, some w1521,
  some w167, some w9368, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w7965, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, some w17372, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4311
]
private def group22_pathWords22 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 290034391585, 0, 444584008225, 508219136545, 0, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 581525184820, 661982312020, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 0, 696108030070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 15156484641, 18127100449, 23211909681, 27792851745, 32267147809, 36345324081,
  40926266145, 45507494689, 0, 0, 14049315234, 18127149474, 0, 27792851730, 31763696034,
  0, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  0, 36345324051, 0, 0, 0, 0, 0, 0, 23498203444,
  27742839092, 31769370932, 36332773684, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 41373894501, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373894486, 43507029366, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 43507029351, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507021401, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 1733919521, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704599860
]⟩

private def group22_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17768423899687, group22_pathWords22, 3, [0, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group22_pathWords22.checked 17768423899687 = true from checked_of_cells (cells := group22_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w1631, some w627, none, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w4192,
  none, some w1092, some w62, some w15758, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, some w15757,
  none, none, none, none, none, none, none, some w81, none, some w325, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w4981, some w4983, some w209, some w14, some w1025, some w4789, some w350,
  some w80, some w2764, none, none, some w183, some w51, some w15, some w1043, some w1619, some w360, some w85, some w204,
  none, none, none, some w158, some w111, some w26848, none, some w1217, some w3068, some w5049, none, none,
  none, none, some w264, some w168, some w27224, some w2600, some w15274, some w15464, none, none, none, none,
  none, some w308, some w169, none, some w282, none, none, none, none, none, none, none,
  some w336, some w174, some w15273, some w1356, none, none, none, none, none, none, none, some w385,
  some w2213, some w2028, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w5041, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, none, none, none, some w24596, some w8453, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17623, some w2802,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w12663
]
private def group22_pathWords23 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444685629985, 508219267105, 0, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444563958100,
  0, 581525184820, 662249698900, 727300186420, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 727261980790, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10861517361, 15725918241, 18630613537, 23211909921, 27792851745, 32368769569, 36345324321,
  40926266145, 43827755041, 0, 0, 14049315234, 18630613554, 23211909906, 27792851730, 31763704194,
  36345324306, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27785860419,
  0, 36345324051, 41381487939, 45456261651, 0, 0, 0, 0, 23211909684,
  27793170740, 31769239860, 36345324084, 40105419060, 45456261684, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40067213430, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 40837006695, 45502121319, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774408281, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 0, 0,
  0, 2506588721, 2841016353, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2506588724, 2737337940, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737337945
]⟩

private def group22_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18043297088039, group22_pathWords23, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group22_pathWords23.checked 18043297088039 = true from checked_of_cells (cells := group22_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w10367, some w11630, some w2356, none, some w2554, some w132, none, none, none, none, none,
  some w6534, some w2355, none, some w2553, some w131, none, some w11733, some w7022, none, none, none, some w9415,
  none, some w11673, some w921, none, some w11732, some w9506, none, none, none, none, some w11649, some w30630,
  none, some w311, none, some w32522, none, none, none, none, none, some w11670, none, none,
  none, none, none, none, none, none, none, none, some w11683, some w31273, some w5909, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w5358, none, none, none, none, none,
  none, none, none, none, none, some w5369, none, none, none, none, none, none,
  none, none, none, none, none, some w18022, some w12776, none, none, some w245, some w3834, none,
  none, none, none, none, some w26084, none, none, some w258, some w4344, none, none, none,
  none, none, none, none, none, some w1373, some w18474, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w15063, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17195, some w23399, none,
  none, some w149, some w3954, none, none, none, none, none, some w14471, none, none, some w312,
  some w9121, none, none, none, none, none, none, none, none, some w1385, some w11103, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w23941
]
private def group22_pathWords24 : PathTable 10 := ⟨#[
  0, 153167877745, 217592387185, 311223231265, 0, 444602098465, 508224447265, 0, 0,
  0, 0, 0, 251662788370, 311223231250, 0, 444602098450, 508224447250, 0,
  653999412130, 728069730610, 0, 0, 0, 311223230995, 0, 444602098195, 508224446995,
  0, 653999411875, 728069730595, 0, 0, 0, 0, 371266333060, 436378670980,
  0, 591147398740, 0, 700641073540, 0, 0, 0, 0, 0,
  442703190085, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 486181274710, 568439546230, 662265365590, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265357640, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700641072265,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433956977, 15728924273, 0, 0, 27188110113, 32285238049, 0,
  0, 0, 0, 0, 15725790994, 0, 0, 27188110098, 32285238034,
  0, 0, 0, 0, 0, 0, 0, 0, 27188109843,
  32285237779, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 30377870422, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 598300273, 849958513, 0, 0, 1737073441, 1985585953,
  0, 0, 0, 0, 0, 982869778, 0, 0, 1737073426,
  1985585938, 0, 0, 0, 0, 0, 0, 0, 0,
  1737073171, 1985585683, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 1899145558
]⟩

private def group22_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18043309703687, group22_pathWords24, 2, [0, 1, 2, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group22_pathWords24.checked 18043309703687 = true from checked_of_cells (cells := group22_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w2356, none, some w2554, some w132, none, none, none, none, none,
  some w26, some w2355, none, some w2553, some w131, none, none, some w50, none, none, none, none,
  none, none, none, none, none, some w56, none, none, none, none, some w27, some w8673,
  some w30944, some w689, some w598, none, none, none, none, none, none, some w31, none, none,
  some w650, none, none, none, none, none, none, none, some w34, none, none, some w1170,
  none, none, none, none, none, none, none, some w39, some w5359, some w9498, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w7014, none, none, none, none, none, none,
  none, none, none, none, none, some w9194, some w130, some w7852, some w14, some w245, some w3834, some w350,
  none, none, none, none, some w7306, some w5521, some w15, some w258, some w4344, some w360, some w124, some w88,
  none, none, none, some w14900, none, some w1583, some w27225, none, some w123, some w93, none, none,
  none, none, some w201, some w82, some w1332, some w3988, some w2986, some w1009, none, none, none, none,
  none, some w239, some w86, none, some w1057, some w1542, none, none, none, none, none, none,
  some w232, some w90, some w5283, some w13176, none, none, none, none, none, none, none, some w268,
  some w113, some w8604, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w7975, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w24081, none, none, some w25102, none, none, none, none,
  none, none, none, none, none, some w936
]
private def group22_pathWords25 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 311223231265, 0, 444602098465, 508224447265, 0, 0,
  0, 0, 0, 251665994770, 311223231250, 0, 444602098450, 508224447250, 0,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444548229460,
  508310004100, 581525189140, 662265427540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265415015, 700638074215, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700638066265,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9572804481, 15729124673, 19451451953, 23211909921, 27188110113, 32285238049, 36345324321,
  0, 0, 0, 0, 15725918226, 19451451954, 23211909906, 27188110098, 32285238034,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 17590278563, 0, 27792851235,
  31769248035, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 31769375252, 36345324308, 41390995028, 43790136916, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 41391589221, 43789879141, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41391588438, 43789879638, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43790124391, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43790136921, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2014554454, 0, 0, 2736882774, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2736866663
]⟩

private def group22_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905872814607, group22_pathWords25, 3, [5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group22_pathWords25.checked 17905872814607 = true from checked_of_cells (cells := group22_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w24, some w1, some w3, some w78, some w11677, some w440, some w1392, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w2400,
  some w112, some w172, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w14, some w1025, some w275, some w350,
  some w80, some w41, none, none, some w17, some w51, some w15, some w1043, some w289, some w360, some w85, some w204,
  none, none, none, some w158, some w111, some w368, some w1158, some w1217, some w16, some w92, none, none,
  none, none, some w73, some w406, some w622, some w1284, none, none, none, none, none, none,
  none, some w87, some w21, none, none, none, none, none, none, none, none, none,
  some w96, some w23, some w1710, some w1069, none, none, none, none, none, none, none, some w115,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1895, none, none, some w193, some w1538, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612, some w11188, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group22_pathWords26 : PathTable 10 := ⟨#[
  0, 182946518065, 251665994785, 298089816865, 371390559265, 444623107105, 508292641825, 581525189665, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444623106340,
  508292641060, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211909921, 27792851745, 31768290081, 36345324321,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27792851730, 31768290066,
  36345324306, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27792851475,
  31768289811, 36345324051, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31769375012, 36345324324, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391773814, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1736786721, 0,
  0, 2557891617, 2844082977, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830, 2737068150, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group22_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18043326448183, group22_pathWords26, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group22_pathWords26.checked 18043326448183 = true from checked_of_cells (cells := group22_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w1631, none, none, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w8675,
  some w633, some w1092, none, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w812, some w1304,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w209, some w14, some w1025, some w275, some w350,
  some w80, some w141, none, none, some w183, some w51, some w15, some w1043, some w289, some w360, some w85, some w142,
  none, none, none, some w158, some w111, some w7872, some w1158, some w1217, none, none, none, none,
  none, none, some w264, some w1571, some w1791, some w2600, none, none, none, none, none, none,
  none, some w752, some w169, none, none, none, none, none, none, none, none, none,
  some w862, some w174, some w7399, some w1793, none, none, none, none, none, none, none, some w1053,
  some w167, some w2450, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1895, none, none, some w772, some w1538, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1670, some w24944, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4124
]
private def group22_pathWords27 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444685629985, 0, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444623102260,
  508292636980, 581525184820, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 696108030070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630613537, 23211909921, 27792851745, 31768290081, 36345324321,
  40926266145, 45507564321, 0, 0, 14049315234, 18630613554, 23211909906, 27792851730, 31768290066,
  36345324306, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 27788943891,
  31768289811, 36345324051, 0, 0, 0, 0, 0, 0, 23211909684,
  27256299828, 31769370932, 36345324084, 0, 0, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 41373882486, 43506751606, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 43506751879, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1736786721, 0,
  0, 2557891361, 2844082977, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2585867350, 2719176822, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719171977
]⟩

private def group22_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18043326448423, group22_pathWords27, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group22_pathWords27.checked 18043326448423 = true from checked_of_cells (cells := group22_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w30204, some w704, none, some w5067, some w6559, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w8675,
  some w633, some w1092, some w2365, some w6220, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w812, some w1304,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w25900, some w25983, some w2665, some w1282, some w1025, some w11352, some w5014,
  some w80, some w19259, none, none, some w183, some w2878, some w4329, some w1043, some w11351, some w12986, some w85, some w29852,
  none, none, none, some w158, some w111, some w7872, some w1158, some w1217, none, none, none, none,
  none, none, some w264, some w1571, some w1791, some w2600, some w13122, some w9365, none, none, none, none,
  none, some w308, some w169, some w7905, some w8578, some w9366, none, none, none, none, none, none,
  some w27323, some w174, some w3287, some w1793, none, none, none, none, none, none, none, some w27608,
  some w167, some w2450, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w28997, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2735,
  none, none, none, none, none, some w1538, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w25599
]
private def group22_pathWords28 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 289499617825, 361691126305, 0, 507684362785, 581486090785, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444623102260,
  508292636980, 581525184820, 661982181460, 696110254420, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 696108030070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11431081521, 14621710881, 18681914145, 23211909681, 27792851745, 31730276897, 36345324081,
  40926266145, 45458350881, 0, 0, 14049315234, 18681914130, 22605695394, 27792851730, 31730272674,
  36342880674, 40926266130, 45458350866, 0, 0, 0, 18630613539, 23211909651, 27788943891,
  31768289811, 36345324051, 0, 0, 0, 0, 0, 0, 23211909684,
  27256299828, 31769370932, 36345324084, 41376184404, 43506890836, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36342672021, 41373886341, 43506890901, 0, 0, 0,
  0, 0, 0, 32306241846, 36945605718, 41376045174, 43506751606, 0, 0,
  0, 0, 0, 0, 0, 35863532391, 41373877607, 43506751879, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506890841, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166500641, 0, 0, 0,
  0, 0, 2844082977, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2841146932
]⟩

private def group22_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17768448545319, group22_pathWords28, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group22_pathWords28.checked 17768448545319 = true from checked_of_cells (cells := group22_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w1631, none, none, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w8675,
  some w633, some w1092, none, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w812, some w1304,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w6883, some w7843, some w11280, some w14, some w1025, some w275, some w350,
  some w80, some w2153, none, none, some w183, some w51, some w15, some w1043, some w289, some w360, some w85, some w2173,
  none, none, none, some w158, some w111, some w7872, some w1158, some w1217, none, none, none, none,
  none, none, some w264, some w1571, some w1791, some w2600, some w1226, some w11547, none, none, none, none,
  none, some w308, some w169, some w1218, none, none, none, none, none, none, none, none,
  some w336, some w174, some w7949, some w9367, none, none, none, none, none, none, none, some w385,
  some w167, some w2450, none, none, none, none, none, none, none, none, some w6943, some w161,
  none, none, none, none, none, none, none, none, none, some w6952, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1895, none, none, some w5497, some w1538, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1670, some w8462, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w14737
]
private def group22_pathWords29 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444685629985, 0, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444623102260,
  508292636980, 581525184820, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 696108030070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434026801, 14870420001, 18681903649, 23211909921, 27792851745, 31768290081, 36345324321,
  40926266145, 45505475361, 0, 0, 14049315234, 18630613554, 23211909906, 27792851730, 31768290066,
  36345324306, 40926266130, 45505475346, 0, 0, 0, 18630613539, 23211909651, 27788943891,
  31768289811, 36345324051, 0, 0, 0, 0, 0, 0, 23211909684,
  27256299828, 31769370932, 36345324084, 41373890132, 43506960724, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945606501, 0, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373890646, 43506960726, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43506751879, 0,
  0, 0, 0, 0, 0, 0, 0, 41373890136, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506951561, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1736786721, 0,
  0, 2555802401, 2844082977, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2585867350, 2844210262, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719184473
]⟩

private def group22_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18043326579239, group22_pathWords29, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group22_pathWords29.checked 18043326579239 = true from checked_of_cells (cells := group22_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w1631, none, none, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w8675,
  some w633, some w1092, none, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1245, some w812, some w1304,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w1899, some w274, some w14, some w1025, some w275, some w350,
  some w80, some w973, none, none, some w183, some w273, some w15, some w1043, some w289, some w360, some w85, some w993,
  none, none, none, some w1052, some w111, some w7872, some w1158, some w1217, none, none, none, none,
  none, none, some w1599, some w8492, some w1791, some w9284, none, none, none, none, none, none,
  none, some w308, some w169, none, none, none, none, none, none, none, none, none,
  some w336, some w174, some w2762, some w1793, none, none, none, none, none, none, none, some w1521,
  some w167, some w2450, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1822, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1895, none, none, some w2738, some w1538, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1670, some w11174, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4124
]
private def group22_pathWords30 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444685629985, 0, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444623102260,
  508292636980, 581525184820, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 661982042230, 696108030070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 14050433569, 18648507169, 23211909921, 27792851745, 31768290081, 36345324321,
  40926266145, 45507494689, 0, 0, 14049315234, 18648507154, 23211909906, 27792851730, 31768290066,
  36345324306, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27788943891,
  31768289811, 36345324051, 0, 0, 0, 0, 0, 0, 23498203444,
  27742839092, 31769370932, 36332773684, 0, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373877622, 43506751606, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 43506751879, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1736786721, 0,
  0, 2557821729, 2844082977, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2585867350, 2719171958, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719171977
]⟩

private def group22_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18043326972455, group22_pathWords30, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group22_pathWords30.checked 18043326972455 = true from checked_of_cells (cells := group22_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w8663, none, some w8674, some w853, none, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w8675,
  some w633, some w1092, some w215, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w812, some w1304,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w7841, some w7303, some w209, some w1282, some w1025, some w12925, some w5014,
  some w80, some w2302, none, none, some w183, some w12781, none, some w1043, some w1871, none, some w85, some w2397,
  none, none, none, some w158, some w111, some w7872, some w1158, some w1217, none, none, none, none,
  none, none, some w264, some w1571, some w1791, some w2600, some w1587, some w1130, none, none, none, none,
  none, some w308, some w169, none, some w1160, none, none, none, none, none, none, none,
  some w336, some w174, some w3287, some w1793, none, none, none, none, none, none, none, some w385,
  some w167, some w9368, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w7965, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, some w1895, some w9125, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4311, some w1788, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w17447
]
private def group22_pathWords31 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 290034391585, 0, 444584008225, 508219136545, 0, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444623102260,
  508292636980, 581525184820, 661982312020, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 696108030070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11430950961, 15156484641, 18630613537, 23211909681, 27792851745, 32267147809, 36345324081,
  40926266145, 45456261921, 0, 0, 14049315234, 18127149474, 0, 27792851730, 31763696034,
  0, 40926266130, 45456261906, 0, 0, 0, 18630613539, 23211909651, 27788943891,
  31768289811, 36345324051, 0, 0, 0, 0, 0, 0, 23211909684,
  27256299828, 31769370932, 36345324084, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 41373894501, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41376045174, 43506751606, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43507029351, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507021401, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 1736786721, 2023047969,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704599860, 2023366964, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2016586070
]⟩

private def group22_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17768456929831, group22_pathWords31, 3, [0, 3, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group22_pathWords31.checked 17768456929831 = true from checked_of_cells (cells := group22_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w3868, some w19559, none, some w228, some w50, none, none, none, some w25,
  none, some w4022, some w19558, none, some w227, some w56, none, none, none, none, some w27, none,
  some w15598, some w689, none, none, none, none, none, none, none, some w31, some w944, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w1170,
  none, none, none, none, none, none, none, some w39, some w1102, some w15715, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w342, some w14, none, some w5006, some w350,
  none, none, none, none, some w1570, some w349, some w15, some w1689, some w5545, some w360, some w124, some w88,
  none, none, none, some w1431, some w111, some w1583, some w15103, some w1217, some w123, some w93, none, none,
  none, none, some w1687, some w82, some w1332, some w15158, none, none, none, none, none, none,
  none, some w1816, some w86, none, none, none, none, none, none, none, none, none,
  some w725, some w90, none, some w5574, none, none, none, none, none, none, none, some w781,
  some w113, some w19039, none, none, none, none, none, none, none, none, some w1576, some w114,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12472, none, none, some w11103, none,
  none, none, none, none, none, none, none, none, some w1685
]
private def group22_pathWords32 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444685620130, 509110129570, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 444685619875, 509110129315,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517100679700, 581525189140, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 700637878375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18631729953, 23211909921, 0, 32318792481, 36345324321,
  0, 0, 0, 0, 15729054738, 18631729938, 23211909906, 27792851250, 32318792466,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 18631729683, 23211909651, 27792851235,
  32318792211, 36345324051, 40926265635, 45507564563, 0, 0, 0, 0, 23229772308,
  27793175060, 31769375252, 36064342548, 0, 0, 0, 0, 0, 0,
  0, 28078973253, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 43507882102, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43507882087, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164483107, 0,
  0, 1985585683, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371284
]⟩

private def group22_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18043360002575, group22_pathWords32, 3, [2, 3, 6]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group22_pathWords32.checked 18043360002575 = true from checked_of_cells (cells := group22_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w3868, none, some w1044, some w228, some w50, none, none, none, some w25,
  none, some w4022, none, some w1327, some w227, some w56, none, none, none, none, some w27, some w344,
  none, some w689, none, some w461, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, some w350,
  none, none, none, none, some w436, some w683, some w15, some w1689, some w2444, some w360, some w124, some w88,
  none, none, none, some w678, some w111, some w1583, some w2443, some w1217, some w123, some w93, none, none,
  none, none, some w563, some w82, some w1332, some w5554, none, some w1588, none, none, none, none,
  none, some w400, some w86, none, none, some w1203, none, none, none, none, none, none,
  some w479, some w90, none, some w5860, none, none, none, none, none, none, none, some w662,
  some w113, some w2172, none, none, none, none, none, none, none, none, some w711, some w114,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2800, none, some w1385, none, none,
  none, some w2166, none, none, none, none, none, some w3646, none, none, none, some w3521,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12659
]
private def group22_pathWords33 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444685620130, 0, 581519383090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 444685619875, 0,
  581519383075, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 581525189140, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 36345324321,
  0, 0, 0, 0, 15729124626, 18630611250, 23211909906, 27792851250, 31763569202,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 18630611235, 23211909651, 27792851235,
  31763569187, 36345324051, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 31769375252, 36345324052, 0, 43513312852, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 0, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 0, 43789949046, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 43789867399, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413203, 0,
  1737073171, 0, 0, 0, 2844222739, 0, 0, 0, 0,
  0, 1704604180, 0, 0, 0, 2844222740, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2736887926
]⟩

private def group22_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18043561329231, group22_pathWords33, 3, [2, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group22_pathWords33.checked 18043561329231 = true from checked_of_cells (cells := group22_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w4835, none, none, none, some w1733, none, some w13, none, none,
  none, none, none, none, none, some w3308, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w1495, none, none, none, none, some w77, some w490,
  none, some w1092, none, some w10459, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, some w1304,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1406, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w209, some w1282, some w1025, some w3980, some w5014,
  some w80, some w141, none, none, some w1898, some w10117, none, some w1043, some w5539, some w11412, some w85, some w142,
  none, none, none, some w678, some w111, none, none, some w1217, none, some w11552, none, none,
  none, none, some w2593, some w168, some w1791, some w11415, none, some w1588, none, none, none, none,
  none, some w752, some w169, none, none, some w7966, none, none, none, none, none, none,
  some w862, some w174, none, some w10309, none, none, none, none, none, none, none, some w1053,
  some w167, some w2349, none, none, none, none, none, none, none, none, some w1129, some w6180,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w14480,
  none, none, none, some w250, none, some w2437, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12570, none, some w3139,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6864
]
private def group22_pathWords34 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 289213553185, 0, 0, 0, 581519485585, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 581519481250,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 696213005635, 0, 0, 0, 0, 371390554420, 444690731860,
  0, 581525184820, 0, 696213005620, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 696108030070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 726154892920, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630613537, 23211909681, 27792851745, 31763671697, 36345324081,
  40926266145, 45507564321, 0, 0, 14049315090, 18075846930, 0, 27792851730, 31763667362,
  36344895906, 40926266130, 45507564306, 0, 0, 0, 18630611235, 23211909651, 0,
  0, 36345324051, 0, 43513312851, 0, 0, 0, 0, 23211872820,
  27793170740, 31769370932, 36345287220, 0, 43513312852, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 0, 0, 43538548581, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 0, 43506833526, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 45384680807, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 45384685176,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1129740433, 0, 0, 0,
  2271560481, 0, 2844222769, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271580468, 0, 2844222772, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2719176312
]⟩

private def group22_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17768683422503, group22_pathWords34, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group22_pathWords34.checked 17768683422503 = true from checked_of_cells (cells := group22_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w704, none, none, some w6559, none, some w13, none, none,
  none, none, none, none, none, some w3308, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w1495, none, none, none, none, some w77, none,
  some w265, some w1092, none, some w5367, none, none, none, none, none, some w66, none, none,
  none, some w8742, none, none, none, none, none, none, some w74, none, none, some w1304,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w32384, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2591, none, some w2665, some w1282, some w1025, some w11352, some w5014,
  some w80, some w449, none, none, some w1898, some w2878, some w11293, some w1043, some w5539, some w27744, some w85, some w204,
  none, none, none, some w678, some w111, none, none, some w1217, none, none, none, none,
  none, none, some w2593, some w168, some w1791, some w11415, none, some w10310, none, none, none, none,
  none, some w3393, some w169, some w7905, none, some w7966, none, none, none, none, none, none,
  some w3400, some w174, none, some w3169, none, none, none, none, none, none, none, some w2811,
  some w167, some w29035, none, none, none, none, none, none, none, none, some w2761, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9965,
  none, none, none, some w250, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12570, none, some w24967,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6082
]
private def group22_pathWords35 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 361691126305, 0, 0, 581486090785, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 581519481250,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 696213005635, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 581525184820, 0, 696616777300, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 696213005125, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 696108030070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696209651320, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9468016785, 0, 18681914145, 23211909681, 27792851745, 31730276897, 36345324081,
  40926266145, 45507564593, 0, 0, 14049315090, 18681914130, 22605695250, 27792851730, 31763667362,
  36342880530, 40926266130, 45507564594, 0, 0, 0, 18630611235, 23211909651, 0,
  0, 36345324051, 0, 0, 0, 0, 0, 0, 23211872820,
  27793170740, 31769370932, 36345287220, 0, 43513312820, 0, 0, 0, 0,
  0, 27792581445, 32373871429, 36342672021, 0, 43538548581, 0, 0, 0,
  0, 0, 0, 32364442710, 36945605718, 0, 43541436534, 0, 0,
  0, 0, 0, 0, 0, 36794746215, 41373877607, 43513103207, 0,
  0, 0, 0, 0, 0, 0, 0, 38960125560, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1130732065, 0, 0, 0,
  2271560481, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271580468, 0, 2719569460, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2836543096
]⟩

private def group22_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17768683426343, group22_pathWords35, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 40
  validPaths := (show group22_pathWords35.checked 17768683426343 = true from checked_of_cells (cells := group22_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w845, none, some w1044, some w228, some w50, none, none, none, some w25,
  none, some w1527, none, some w1327, some w227, some w56, none, none, none, none, some w27, none,
  none, some w689, none, some w461, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, some w350,
  none, none, none, none, none, some w683, some w15, some w1689, some w2444, some w360, some w124, some w88,
  none, none, none, some w678, some w111, some w1583, some w2443, some w1217, some w123, some w93, none, none,
  none, none, some w563, some w82, some w1332, some w5554, some w928, some w1588, none, none, none, none,
  none, some w675, some w86, some w958, none, some w1203, none, none, none, none, none, none,
  some w725, some w90, none, some w9383, none, none, none, none, none, none, none, some w781,
  some w113, some w2172, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2800, none, none, none, none,
  none, some w11216, none, none, none, none, none, none, none, none, none, some w10064
]
private def group22_pathWords36 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434890119730, 0, 581519383090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 434890119715, 0,
  581519383075, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 581525189140, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 36345324321,
  0, 0, 0, 0, 0, 18630611250, 23211909906, 27792851250, 31763569202,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 18630611235, 23211909651, 27792851235,
  31763569187, 36345324051, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 31769375252, 36345324052, 41391584852, 43513312852, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36946712421, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 43790076246, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43789867399, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413203, 0,
  0, 0, 0, 0, 2841014563, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2736879188
]⟩

private def group22_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18043561361935, group22_pathWords36, 3, [2, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group22_pathWords36.checked 18043561361935 = true from checked_of_cells (cells := group22_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, none, some w994, none, some w1733, none, some w13, none, none,
  none, none, none, none, none, some w3308, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w1495, none, none, none, none, some w77, none,
  none, some w1092, none, some w5367, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, some w7498,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1406, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2591, none, some w26145, some w5523, some w1025, some w3980, some w18584,
  some w80, some w449, none, none, some w1898, some w683, none, some w1043, some w5539, none, some w85, some w204,
  none, none, none, some w678, some w111, none, none, some w1217, none, none, none, none,
  none, none, some w2593, some w168, some w1791, some w11415, some w1226, some w29037, none, none, none, none,
  none, some w3393, some w169, some w1218, none, some w11551, none, none, none, none, none, none,
  some w3400, some w174, none, some w9367, none, none, none, none, none, none, none, some w2811,
  some w167, some w2349, none, none, none, none, none, none, none, none, some w2761, some w29036,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3507,
  none, none, none, some w250, none, some w3266, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12570, none, some w12645,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1595
]
private def group22_pathWords37 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 434923674145, 0, 581519485585, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 581519481250,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 696213005635, 0, 0, 0, 0, 371390554420, 0,
  0, 581525184820, 0, 696616777300, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 696212993110, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 726154892920, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9468016785, 0, 18109274657, 22606813729, 27792851745, 31763671697, 36293679649,
  40926266145, 45507564593, 0, 0, 14049315090, 18630611250, 0, 27792851730, 31763667362,
  0, 40926266130, 45507564594, 0, 0, 0, 18630611235, 23211909651, 0,
  0, 36345324051, 0, 0, 0, 0, 0, 0, 23211872820,
  27793170740, 31769370932, 36345287220, 41373890132, 43513112372, 0, 0, 0, 0,
  0, 27792581445, 32373871429, 36945606501, 0, 43513312069, 0, 0, 0,
  0, 0, 0, 32364442710, 36945605718, 0, 43506960726, 0, 0,
  0, 0, 0, 0, 0, 36794746215, 41373877607, 45384680807, 0,
  0, 0, 0, 0, 0, 0, 0, 38960125560, 43513103224,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1167618849, 0, 0, 0,
  2271560481, 0, 2841015073, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271580468, 0, 2719582004, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2721339000
]⟩

private def group22_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17768683553319, group22_pathWords37, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group22_pathWords37.checked 17768683553319 = true from checked_of_cells (cells := group22_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w9431, some w1111, some w1044, none, some w50, none, none, none, none,
  none, none, none, none, none, some w56, none, none, none, none, some w27, some w8673,
  none, some w689, some w598, some w461, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w9194, some w130, some w139, some w14, none, none, some w350,
  none, none, none, none, some w7306, some w683, some w15, some w1689, some w2444, some w360, some w124, some w88,
  none, none, none, some w678, none, some w1583, some w4781, some w7910, some w123, some w93, none, none,
  none, none, some w201, some w82, some w1332, some w3988, some w2986, some w1009, none, none, none, none,
  none, some w239, some w86, none, some w1057, some w1203, none, none, none, none, none, none,
  some w232, some w90, none, some w4380, none, none, none, none, none, none, none, some w268,
  some w113, some w11574, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w7975, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2799, none, some w312,
  none, none, none, some w12714, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3646, none, none, none, some w12715,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w25103
]
private def group22_pathWords38 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444550453810, 508217039410, 581519383090,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444548229460,
  0, 581525189140, 662265427540, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9572804481, 15729124673, 18630613553, 23211909921, 0, 0, 36345324321,
  0, 0, 0, 0, 15725918226, 18630611250, 23211909906, 27792851250, 31763569202,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 18630611235, 0, 27792851235,
  31763564963, 36344961443, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 31769375252, 36345324308, 41390995028, 43790136916, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 41391589221, 43790206821, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 43776317558, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43790144871, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43790136921, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164413202, 0, 1737073426,
  0, 0, 0, 2841016338, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704604180, 0, 0, 0, 2841016340, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2736884054
]⟩

private def group22_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906124472847, group22_pathWords38, 3, [1, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group22_pathWords38.checked 17906124472847 = true from checked_of_cells (cells := group22_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w8663, none, some w8674, some w853, some w1733, none, some w13, none, none,
  none, some w9413, none, none, none, some w3308, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w1495, none, none, none, none, some w77, some w7449,
  none, some w1092, some w215, some w32386, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, some w32385,
  none, none, none, none, none, none, none, some w81, none, some w6579, none, none,
  none, none, none, none, none, none, some w94, some w1406, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w7841, some w7303, some w209, some w1282, some w1025, some w12925, some w5014,
  some w80, some w2302, none, none, some w1898, some w26148, some w12822, some w1043, some w10172, none, some w85, some w2397,
  none, none, none, some w678, some w111, none, none, some w1217, none, some w29038, none, none,
  none, none, some w2593, some w168, some w1791, some w11415, some w5277, some w1130, none, none, none, none,
  none, some w3393, some w169, none, some w1160, some w6525, none, none, none, none, none, none,
  some w3400, some w174, none, some w8594, none, none, none, none, none, none, none, some w2811,
  some w167, some w2349, none, none, none, none, none, none, none, none, some w2761, some w161,
  none, none, none, none, none, none, none, none, none, some w7965, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12570, none, some w10088,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24966
]
private def group22_pathWords39 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 290034391585, 0, 444584008225, 508219136545, 581519485585, 0,
  728121033505, 0, 0, 0, 298089388450, 0, 0, 0, 581519481250,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 696213005635, 0, 0, 0, 0, 371390554420, 444580669780,
  0, 581525184820, 661982312020, 696209799220, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 696209651830, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696212735335, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 726154892920, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11430950961, 15156484641, 18630613537, 23211909681, 27792851745, 32267147809, 36345324081,
  40926266145, 45456261921, 0, 0, 14049315090, 18127149330, 23211481506, 27792851730, 31763695890,
  0, 40926266130, 45456261906, 0, 0, 0, 18630611235, 23211909651, 0,
  0, 36345324051, 0, 43513112451, 0, 0, 0, 0, 23211872820,
  27793170740, 31769370932, 36345287220, 38960395860, 43507021396, 0, 0, 0, 0,
  0, 27792581445, 32373871429, 0, 41373894501, 45384697701, 0, 0, 0,
  0, 0, 0, 32364442710, 36945605718, 0, 43513295958, 0, 0,
  0, 0, 0, 0, 0, 36794746215, 41373877607, 45384680807, 0,
  0, 0, 0, 0, 0, 0, 0, 38960125560, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507021401, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271580468, 0, 2841016372, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2719568952
]⟩

private def group22_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17768691810855, group22_pathWords39, 3, [3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group22_pathWords39.checked 17768691810855 = true from checked_of_cells (cells := group22_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w6547, none, some w1592, some w614, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w172, none, some w419, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1233, some w3979, some w350,
  some w79, some w41, none, none, some w17, some w121, some w15, none, none, some w360, none, some w456,
  none, none, none, some w158, some w111, some w368, none, some w1217, some w16, some w176, none, none,
  none, none, some w156, some w22, some w622, some w2336, none, some w2218, none, none, none, none,
  none, some w146, some w21, none, none, some w1110, none, none, none, none, none, none,
  some w159, some w23, none, some w3170, none, none, none, none, none, none, none, some w200,
  some w35, some w187, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5492, some w193, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6066, some w1581, none, none, none, none, none, none, none, none,
  none, some w2284
]
private def group22_pathWords40 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444685625905, 0, 581519452465, 654820256305,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 581525188900, 0, 696113460820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792851505, 31763638577, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  36345324306, 0, 43914847554, 0, 0, 0, 18630613539, 23211909651, 27792851475,
  0, 36345324051, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 31769375012, 36345295140, 0, 43914847524, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 43774220406, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271580961, 2557891617, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2467452536,
  2735887992, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737137545
]⟩

private def group22_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18044366635671, group22_pathWords40, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group22_pathWords40.checked 18044366635671 = true from checked_of_cells (cells := group22_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells41 : List (Option (WordWitness 10)) := [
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
  none, none, some w264, some w168, some w1791, some w2600, none, some w1036, none, none, none, none,
  none, some w752, some w169, none, none, some w1110, none, none, none, none, none, none,
  some w862, some w174, none, some w10309, none, none, none, none, none, none, none, some w1053,
  some w167, some w2450, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2525,
  none, some w4749, none, none, none, some w2437, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4311, none, none, none, some w3139,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14738
]
private def group22_pathWords41 : PathTable 10 := ⟨#[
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
  27793170740, 31769370932, 36345324084, 0, 43546867284, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 0, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 0, 43506833526, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 43506751879, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413233, 0, 1737052961, 0,
  0, 0, 2844222769, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704599860, 0, 0, 0, 2844222772, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2719193206
]⟩

private def group22_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18044366635815, group22_pathWords41, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group22_pathWords41.checked 18044366635815 = true from checked_of_cells (cells := group22_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells42 : List (Option (WordWitness 10)) := [
  none, none, some w166, some w697, none, none, none, none, none, some w2469, none, none,
  some w5600, none, none, none, none, some w2999, none, some w50, none, none, none, some w25,
  none, some w1527, none, some w2837, none, some w56, none, none, none, none, some w5058, none,
  none, some w19642, none, some w419, none, none, none, none, none, some w4841, none, none,
  none, none, none, none, none, none, none, none, some w4853, none, none, some w11756,
  none, none, none, none, none, none, none, some w4856, none, none, none, none,
  none, none, none, none, none, none, some w5352, some w446, none, none, none, none,
  none, none, none, none, none, some w5629, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, none, some w116, some w1282, none, none, some w5014,
  none, none, none, none, some w613, some w121, none, some w1689, some w7340, none, some w124, some w88,
  none, none, none, some w14898, some w111, some w1583, some w6118, some w1217, some w123, some w93, none, none,
  none, none, some w656, some w5537, some w27227, some w6478, some w11505, some w29082, none, none, none, none,
  none, some w773, some w5548, some w10232, none, some w11558, none, none, none, none, none, none,
  some w832, some w5834, none, some w29052, none, none, none, none, none, none, none, some w870,
  some w6495, some w795, none, none, none, none, none, none, none, none, some w972, some w29081,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17265, none, none, none, some w1295,
  none, some w11216, none, none, none, none, none, none, none, some w12571, none, some w17751,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2529
]
private def group22_pathWords42 : PathTable 10 := ⟨#[
  0, 0, 217592587585, 298089816625, 0, 0, 0, 0, 0,
  696749876545, 0, 0, 211617810850, 0, 0, 0, 0, 581519358370,
  0, 728121033010, 0, 0, 0, 298089816595, 0, 434890119715, 0,
  581519354515, 0, 728121032995, 0, 0, 0, 0, 371390554900, 0,
  0, 581525185300, 0, 696113460820, 0, 0, 0, 0, 0,
  444690739525, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982065750, 0, 0, 696749855830, 0, 0, 0,
  0, 0, 0, 0, 591131657575, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662013499000, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696611334025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 0, 18630611745, 23211909681, 0, 0, 36345324081,
  0, 0, 0, 0, 15442793490, 18630611730, 0, 27792851250, 31763544482,
  0, 40926265650, 45507564562, 0, 0, 0, 17572403747, 23211909651, 27792851235,
  31763540627, 36345324051, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793171220, 31769371412, 36345295380, 41375856212, 43546666772, 0, 0, 0, 0,
  0, 27792712005, 32373879109, 36945729381, 0, 43546865989, 0, 0, 0,
  0, 0, 0, 32366531670, 36945728598, 0, 43538418006, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41375843687, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43546657144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1167618339, 0,
  0, 0, 2271559971, 0, 2841014563, 0, 0, 0, 0,
  0, 0, 0, 2271580948, 0, 2721679124, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2719241848
]⟩

private def group22_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17769488761359, group22_pathWords42, 3, [2, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group22_pathWords42.checked 17769488761359 = true from checked_of_cells (cells := group22_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w6547, none, some w1592, some w614, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, some w419, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1233, some w3979, some w350,
  some w79, some w41, none, none, some w17, some w121, some w15, none, none, some w360, none, some w456,
  none, none, none, some w158, some w111, some w368, none, some w1217, some w16, some w92, none, none,
  none, none, some w156, some w22, some w622, some w2336, some w343, some w1526, none, none, none, none,
  none, some w191, some w21, some w284, none, some w1110, none, none, none, none, none, none,
  some w222, some w23, none, some w1949, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5492, some w193, some w17814, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1991, some w17813, none, none, none, none, none, none, none, none,
  none, some w14751
]
private def group22_pathWords43 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444685625905, 0, 581519452465, 654820256305,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 696113460820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792851505, 31763638577, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  36345324306, 0, 43914847554, 0, 0, 0, 18630613539, 23211909651, 27792851475,
  0, 36345324051, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 31769375012, 36345295140, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650981, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 43914830934, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271580961, 2557891617, 2744477473, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2468632184,
  2744468088, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735896153
]⟩

private def group22_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18044366701079, group22_pathWords43, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group22_pathWords43.checked 18044366701079 = true from checked_of_cells (cells := group22_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w1631, none, some w807, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w1162,
  none, some w1092, none, some w419, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1245, none, some w1304,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w1899, some w116, some w14, some w1025, some w4789, some w350,
  some w80, some w973, none, none, some w183, some w121, some w15, some w1043, none, some w360, some w85, some w993,
  none, none, none, some w1052, some w111, some w1121, none, some w1217, none, none, none, none,
  none, none, some w1599, some w8492, some w1791, some w9284, none, some w1036, none, none, none, none,
  none, some w308, some w169, none, none, some w1110, none, none, none, none, none, none,
  some w336, some w174, some w2762, some w5854, none, none, none, none, none, none, none, some w1521,
  some w167, some w2450, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1822, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4116,
  none, some w2425, none, none, none, some w11238, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4311, none, none, none, some w1943,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w25005
]
private def group22_pathWords44 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444685629985, 0, 581519514145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 581525184820, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 0, 696108030070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 14050433569, 18630611745, 23211909921, 27792851745, 32368769569, 36345324321,
  40926266145, 45507494689, 0, 0, 14049315234, 18630611730, 23211909906, 27792851730, 0,
  36345324306, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  0, 36345324051, 0, 0, 0, 0, 0, 0, 23498203444,
  27742839092, 31769370932, 36332773684, 0, 43546867284, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373877622, 43507091286, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 43506751879, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1165529889, 0, 1702400801, 0,
  0, 0, 2844218417, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704599860, 0, 0, 0, 2744677972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2721679190
]⟩

private def group22_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18044367159847, group22_pathWords44, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group22_pathWords44.checked 18044367159847 = true from checked_of_cells (cells := group22_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w9431, some w1111, none, none, some w579, none, none, none, none,
  none, none, none, none, none, some w56, none, none, none, none, some w27, some w8673,
  none, some w689, some w598, some w3329, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w130, some w116, some w14, none, none, some w350,
  none, some w2765, none, none, some w613, some w121, some w15, some w1689, some w11357, some w360, some w124, some w88,
  none, none, none, some w14900, none, some w1583, some w4781, none, some w123, some w93, none, none,
  none, none, some w656, some w82, some w1332, some w6478, some w6143, some w29382, none, none, none, none,
  none, some w773, some w86, none, some w1057, some w7986, none, none, none, none, none, none,
  some w832, some w90, none, some w29378, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w7975, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6837, none, some w312,
  none, none, none, some w12714, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7782, none, none, none, some w12715,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2383
]
private def group22_pathWords45 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444550453810, 508217039410, 0,
  0, 702637560850, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444548229460,
  0, 581525189140, 662265427540, 726689936980, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 15729124673, 18630611745, 23211909921, 0, 0, 36345324321,
  0, 43914847553, 0, 0, 15442793490, 18630611730, 23211909906, 27792851250, 31763564850,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 17590278563, 0, 27792851235,
  31763564963, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 31769375252, 36345295380, 39495169620, 43911641108, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 41391589221, 45418121061, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 0, 43911485558, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43790136921, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164411186, 0, 1737073426,
  0, 0, 0, 2841016338, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737044500, 0, 0, 0, 2841016340, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2838631510
]⟩

private def group22_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906929779215, group22_pathWords45, 3, [1, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group22_pathWords45.checked 17906929779215 = true from checked_of_cells (cells := group22_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w15515, none, some w8674, some w853, some w807, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w7449,
  none, some w1092, some w215, some w419, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, some w1304,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w7841, some w7303, some w116, some w14976, some w1025, some w1901, some w5014,
  some w80, some w2302, none, none, some w183, some w121, none, some w1043, some w1871, some w1573, some w85, some w2397,
  none, none, none, some w158, some w111, none, none, some w1217, none, none, none, none,
  none, none, some w264, some w168, some w1791, some w2600, some w1587, some w1130, none, none, none, none,
  none, some w308, some w169, none, some w1160, some w1110, none, none, none, none, none, none,
  some w336, some w174, none, some w3169, none, none, none, none, none, none, none, some w385,
  some w167, some w9368, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w7965, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, some w17353, none, none, none, some w14825, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4311, none, none, none, some w10088,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17737
]
private def group22_pathWords46 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089421345, 0, 444584008225, 508219136545, 581519514145, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444580669780,
  0, 581525184820, 661982312020, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 696108030070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11430950961, 15156484641, 18630611745, 23211514401, 27792851745, 31763700257, 36345324081,
  40926266145, 45456261921, 0, 0, 14049315234, 18630611730, 0, 27792851730, 31763696034,
  36344969634, 40926266130, 45456261906, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 36345324051, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 31769370932, 36345324084, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 41373894501, 43507091301, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 43541436534, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43507029351, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507021401, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 1698929185, 0,
  0, 0, 2841016369, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704599860, 0, 0, 0, 2841016372, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2719189334
]⟩

private def group22_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17769497117223, group22_pathWords46, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group22_pathWords46.checked 17769497117223 = true from checked_of_cells (cells := group22_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, none, some w5609, none, some w807, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w8675,
  some w633, some w1092, none, some w419, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w812, some w1304,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w1282, some w1025, some w1901, some w5014,
  some w80, some w449, none, none, some w183, some w121, none, some w1043, none, some w1573, some w85, some w204,
  none, none, none, some w158, some w111, some w7872, some w1158, some w1217, none, none, none, none,
  none, none, some w264, some w1571, some w1791, some w2600, none, some w1036, none, none, none, none,
  none, some w308, some w169, none, none, some w1110, none, none, none, none, none, none,
  some w336, some w174, some w3287, some w1793, none, none, none, none, none, none, none, some w385,
  some w167, some w6162, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w17264,
  none, some w1895, none, none, none, some w1538, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4311, none, none, none, some w17740,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w24951
]
private def group22_pathWords47 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 444617431585, 0, 581519514145, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444623102260,
  508292636980, 581525184820, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 696108030070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 23211909681, 27792851745, 31763700257, 36345324081,
  40926266145, 45507564593, 0, 0, 14049315234, 18630611730, 0, 27792851730, 0,
  36344969634, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27788943891,
  31768289811, 36345324051, 0, 0, 0, 0, 0, 0, 23211909684,
  27256299828, 31769370932, 36345324084, 0, 43546867284, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41376045174, 43506751606, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43507090791, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166647857, 0, 1736786721, 0,
  0, 0, 2844082977, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704599860, 0, 0, 0, 2719193172, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2719193174
]⟩

private def group22_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17769522283047, group22_pathWords47, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group22_pathWords47.checked 17769522283047 = true from checked_of_cells (cells := group22_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w704, none, none, some w6559, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, some w255, none, none, none, none, none, none, some w77, none,
  some w265, some w1092, none, some w6220, none, none, none, none, none, some w66, none, some w1326,
  none, some w1934, none, none, none, none, none, none, some w74, none, none, some w1304,
  none, none, none, none, none, none, none, some w81, none, some w2229, none, none,
  none, none, none, none, none, none, some w94, some w8739, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2665, some w1156, none, none, some w7911,
  none, some w449, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w264, none, none, some w2600, none, some w11556, none, none, none, none,
  none, none, none, some w15176, none, some w11555, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w161,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w11059,
  some w17338, none, none, some w250, none, some w1993, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w23704, none, none, some w8421, none, some w24945,
  none, none, none, none, none, none, none, some w2111, none, some w4131, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17906
]
private def group22_pathWords48 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 361691126305, 0, 0, 581486090785, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  581519909395, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 581525184820, 0, 696110254420, 0, 0, 0, 0, 0,
  444690731845, 0, 581482752325, 0, 696110254405, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 696108030070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696110107015, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108275320, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18681914145, 23211885345, 0, 0, 36345299745,
  0, 45507564593, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  0, 0, 36345324084, 0, 43543660884, 0, 0, 0, 0,
  0, 0, 0, 36342769989, 0, 43543660869, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1233609505, 1502044961, 0, 0,
  2271560481, 0, 2839896865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1446062740, 0, 0, 2309109332, 0, 2719180180, 0, 0, 0,
  0, 0, 0, 0, 2309100357, 0, 2844222277, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2840868472
]⟩

private def group22_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17770562474535, group22_pathWords48, 2, [0, 3, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group22_pathWords48.checked 17770562474535 = true from checked_of_cells (cells := group22_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w70, none, none, none, none,
  some w26, some w2, some w10385, some w9431, some w1111, some w69, none, some w50, none, none, none, none,
  none, none, none, none, none, some w56, none, none, none, none, some w27, some w8673,
  none, some w689, some w598, some w32524, none, none, none, none, none, some w31, none, none,
  none, some w825, none, none, none, none, none, none, some w34, none, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, some w8746, none, none,
  none, none, none, none, none, none, some w47, some w7015, none, none, none, none,
  none, none, none, none, none, some w6585, none, none, none, none, none, none,
  none, none, none, none, none, some w9194, some w130, some w139, some w14, none, some w320, some w350,
  none, none, none, none, some w7306, some w26291, some w15, some w1689, some w328, some w360, some w124, some w88,
  none, none, none, some w26290, some w3146, some w1583, some w18435, some w18624, some w123, some w93, none, none,
  none, none, some w201, some w82, some w1332, some w3988, some w2986, some w1009, none, none, none, none,
  none, some w239, some w86, none, some w1057, some w3172, none, none, none, none, none, none,
  some w232, some w90, none, some w11573, none, none, none, none, none, none, none, some w268,
  some w113, some w19084, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w13172, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w9121, some w17517, none, some w12714, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24201, none, some w936, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group22_pathWords49 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 581519909665, 0,
  0, 0, 0, 251665994770, 298089816850, 371381803570, 444550453810, 508217039410, 581519909650,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444548229460,
  0, 581525189140, 662265427540, 700642190740, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700642313575, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700638123640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700642190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9572804481, 15729124673, 18630613553, 23211909921, 0, 31764095777, 36345324321,
  0, 0, 0, 0, 15725918226, 19686457650, 23211909906, 27792851250, 31764095762,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 19686457635, 23211884835, 27792851235,
  31764087075, 36345299235, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 31769375252, 36345324308, 41390995028, 43790136916, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 41391589221, 43776575333, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 43790144598, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43780752743, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43780629833, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1985585938, 2271581202, 0, 2841016338, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2168100199, 0, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group22_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17908003521039, group22_pathWords49, 3, [1, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group22_pathWords49.checked 17908003521039 = true from checked_of_cells (cells := group22_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w24, some w3076, some w8663, some w30419, some w8674, some w853, some w8048, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, some w255, none, none, none, none, none, none, some w77, some w7449,
  none, some w1092, some w215, some w32361, none, none, none, none, none, some w66, none, none,
  none, some w1151, none, none, none, none, none, none, some w74, none, none, some w1304,
  none, none, none, none, none, none, none, some w81, none, some w1753, none, none,
  none, none, none, none, none, none, some w94, some w8739, none, none, none, none,
  none, none, none, none, none, some w672, none, none, none, none, none, none,
  none, none, none, none, none, some w7841, some w7303, some w14943, some w1156, some w1025, some w1995, some w7911,
  some w80, some w2302, none, none, some w12770, some w14942, some w1174, some w1043, some w2119, some w8537, some w85, some w2397,
  none, none, none, some w158, some w111, none, some w1432, some w1217, none, none, none, none,
  none, none, some w264, some w168, some w1791, some w2600, some w1587, some w1130, none, none, none, none,
  none, some w308, some w169, none, some w1160, some w3683, none, none, none, none, none, none,
  some w336, some w174, none, some w11548, none, none, none, none, none, none, none, some w385,
  some w167, some w19057, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w11557, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w9125, some w250, none, some w14825, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24208, none, some w2588, none, none, none, none, none, none,
  none, none, none, some w1595
]
private def group22_pathWords50 : PathTable 10 := ⟨#[
  0, 182946518065, 242503424545, 290034391585, 371383900705, 444584008225, 508219136545, 581519909425, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  581519909395, 0, 0, 0, 0, 0, 0, 371390554420, 444580669780,
  0, 581525184820, 661982312020, 696112342420, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 696108287845, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 696108030070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696112465255, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108275320, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696112342345,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11430950961, 15156484641, 19686458145, 23211885345, 27792851745, 31764087585, 36345299745,
  40926266145, 45456261921, 0, 0, 15156464034, 19686458130, 23211885330, 27792851730, 31764087570,
  36345299730, 40926266130, 45456261906, 0, 0, 0, 18630613539, 23211909651, 0,
  31764095507, 36345324051, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 31769370932, 36345324084, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 41373894501, 43541694309, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 43507029078, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43545871719, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43545748809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2023047969,
  2271560481, 0, 2841016369, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2200606055, 0, 2719171943,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2721339000
]⟩

private def group22_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17770570859047, group22_pathWords50, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group22_pathWords50.checked 17770570859047 = true from checked_of_cells (cells := group22_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w2356, some w1228, some w2554, some w132, some w70, none, none, none, none,
  some w26, some w2355, some w1227, some w2553, some w131, some w69, some w228, some w50, none, none, none, some w9415,
  some w5603, some w11673, some w921, some w255, some w227, some w56, none, none, none, none, some w27, none,
  none, some w689, none, none, none, none, none, none, none, some w31, none, none,
  some w650, some w825, none, none, none, none, none, none, some w34, none, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, some w9498, none, none,
  none, none, none, none, none, none, some w47, some w7015, none, none, none, none,
  none, none, none, none, none, some w7014, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w18145, some w14, some w2147, some w320, some w350,
  none, none, none, none, none, some w5521, some w15, some w2146, some w328, some w360, some w124, some w88,
  none, none, none, some w18146, some w111, some w7870, some w1432, some w1217, some w123, some w93, none, none,
  none, none, some w563, some w82, some w1332, some w5554, none, none, none, none, none, none,
  none, some w675, some w86, none, some w6153, some w1542, none, none, none, none, none, none,
  some w725, some w90, some w1873, some w13176, none, none, none, none, none, none, none, some w781,
  some w113, some w8602, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w29020, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14591
]
private def group22_pathWords51 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 311223231265, 371385279265, 444602098465, 508224447265, 581519909665, 0,
  0, 0, 0, 251665994770, 311223231250, 371385279250, 444602098450, 508224447250, 581519909650,
  654820250530, 728121033010, 0, 0, 0, 311223230995, 371385278995, 444602098195, 508224446995,
  581519909395, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 581525189140, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700638074215, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700638123640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700638066265,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 19451451937, 23211909921, 27787895585, 31764095777, 36345324321,
  0, 0, 0, 0, 0, 19451451954, 23211909906, 27787895570, 31764095762,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 19451451939, 23211909651, 27787895315,
  31764095507, 36345324051, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 31769375252, 36345324052, 0, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 0, 41373960037, 43789879141, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 41391573110, 43789879638, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43789882727, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43508069977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2018091539
]⟩

private def group22_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18045457154575, group22_pathWords51, 3, [2, 6]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group22_pathWords51.checked 18045457154575 = true from checked_of_cells (cells := group22_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w937, some w299, some w2611, some w70, some w110, some w13, none, none,
  none, some w2, none, some w298, none, some w69, none, some w12, none, none, none, some w25,
  none, some w1075, none, some w255, none, none, none, none, none, none, some w77, some w8675,
  some w633, some w1092, none, none, none, none, none, none, none, some w66, none, none,
  none, some w1151, none, none, none, none, none, none, some w74, none, some w812, some w32341,
  none, none, none, none, none, none, none, some w81, none, some w3093, none, none,
  none, none, none, none, none, none, some w94, some w8739, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w1156, some w1025, some w7346, some w7911,
  some w80, some w449, none, none, some w183, some w51, some w1174, some w1043, some w7345, some w8537, some w85, some w204,
  none, none, none, some w158, some w111, some w7872, some w1432, some w1217, none, none, none, none,
  none, none, some w264, some w1571, some w1791, some w2600, none, none, none, none, none, none,
  none, some w308, some w169, none, none, some w3683, none, none, none, none, none, none,
  some w336, some w174, some w3287, some w11545, none, none, none, none, none, none, none, some w385,
  some w167, some w19054, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, some w5219, some w1538, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w7806, some w24942, none, none, none, none, none, none, none, none,
  none, some w4124
]
private def group22_pathWords52 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390167585, 444617827105, 508292250145, 581519909665, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 444617827090, 0, 581519909650,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 444617826835, 0,
  581519909395, 0, 0, 0, 0, 0, 0, 371390554420, 444623102260,
  508292636980, 581525184820, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 696108287845, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 696108275830, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108287335, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108275320, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211885345, 27792851745, 31768265505, 36345299745,
  40926266145, 45507564593, 0, 0, 14049315234, 18630613554, 23211885330, 27792851730, 31768265490,
  36345299730, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27788943891,
  31764095507, 36345324051, 0, 0, 0, 0, 0, 0, 23211909684,
  27256299828, 31769370932, 36345324084, 0, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 0, 43541694309, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41376045174, 43506767958, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43541693799, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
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
  2719172952, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719171977
]⟩

private def group22_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18045473931815, group22_pathWords52, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group22_pathWords52.checked 18045473931815 = true from checked_of_cells (cells := group22_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w3075, some w166, some w3, none, none, none, some w70, none, some w2469, none, none,
  some w26, some w2, some w3702, some w3868, none, some w69, some w228, some w579, none, none, none, some w25,
  some w3864, some w4022, none, some w255, some w227, some w56, none, none, none, none, some w27, none,
  none, some w689, none, some w419, none, none, none, none, none, some w31, none, none,
  none, some w825, none, none, none, none, none, none, some w34, none, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w130, some w116, some w14, none, some w320, some w1323,
  none, some w2765, none, none, some w613, some w121, some w15, some w1689, some w328, some w1333, some w124, some w88,
  none, none, none, some w158, some w111, some w1583, some w1432, some w1217, some w123, some w93, none, none,
  none, none, some w656, some w82, some w1332, some w6478, none, some w1036, none, none, none, none,
  none, some w773, some w86, none, none, some w1110, none, none, none, none, none, none,
  some w832, some w90, none, some w1770, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2525,
  none, none, none, some w5492, none, some w2664, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12571, none, some w1943,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2529
]
private def group22_pathWords53 : PathTable 10 := ⟨#[
  0, 181353801025, 217592587585, 298089816865, 0, 0, 0, 581519909665, 0,
  696749876545, 0, 0, 251665994770, 298089816850, 371390157730, 444685620130, 0, 581519909650,
  654820250530, 702637560850, 0, 0, 0, 298089816595, 371390157475, 444685619875, 0,
  581519909395, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 581525189140, 0, 696113460820, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 15729124673, 18630611745, 23211909921, 0, 31764095777, 36344992545,
  0, 43914847553, 0, 0, 15442793490, 18630611730, 23211909906, 27792851250, 31764095762,
  36344992530, 40926265650, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27792851235,
  31764095507, 36345324051, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 31769375252, 36345295380, 0, 43546867284, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 0, 43789883510, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413233, 0, 0, 0,
  2271580961, 0, 2844222785, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271580948, 0, 2744677972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2719241848
]⟩

private def group22_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18046514119183, group22_pathWords53, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group22_pathWords53.checked 18046514119183 = true from checked_of_cells (cells := group22_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells54 : List (Option (WordWitness 10)) := [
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
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w24298
]
private def group22_pathWords54 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 0, 1164550945, 0, 0, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271551796
]⟩

private def group22_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18047587861159, group22_pathWords54, 3, [0, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group22_pathWords54.checked 18047587861159 = true from checked_of_cells (cells := group22_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, some w730, none, some w3191, none, some w228, some w50, none, none, none, some w25,
  some w1589, none, some w3190, none, some w227, some w56, none, none, none, none, some w27, some w344,
  some w401, some w5898, none, none, none, none, none, none, none, some w31, none, some w846,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, none,
  none, none, none, none, some w436, some w1540, some w15, none, some w1846, some w913, some w124, some w88,
  none, none, none, some w5518, some w111, none, some w1817, some w881, some w123, some w93, none, none,
  none, none, some w563, some w82, some w12919, some w1272, none, none, none, none, none, none,
  none, some w400, some w1402, some w5015, none, none, none, none, none, none, none, none,
  some w479, some w90, none, none, none, none, none, none, none, none, none, some w662,
  some w113, some w7419, none, none, none, none, none, none, none, none, some w711, some w114,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3805, some w2109, none, none,
  some w6055, none, none, none, none, none, none, some w4534, none, none, some w6056, none,
  none, none, none, none, none, none, none, none, some w5488
]
private def group22_pathWords55 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 0, 517918167970, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361154255395, 0, 517918167715,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  517983049300, 581592883540, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 15729124626, 17556871730, 23211909906, 0, 32369885490,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 17556871715, 23211909651, 0,
  32369885475, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 31837069652, 36349555220, 0, 0, 0, 0, 0, 0,
  0, 27793175061, 31837069637, 36349555221, 0, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 43789937031, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 982930450, 1164550930, 0, 0,
  2023117842, 0, 0, 0, 0, 0, 0, 1164550675, 0,
  0, 2023117843, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1989816852
]⟩

private def group22_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18047587862095, group22_pathWords55, 3, [1, 2, 3, 6]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group22_pathWords55.checked 18047587862095 = true from checked_of_cells (cells := group22_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w974, none, some w59, none, some w614, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w265, some w1039, none, some w801, none, none, none, none, none, some w4, none, some w68,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w209, some w14, none, some w1673, some w188,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w254, none, none, none,
  none, none, none, some w158, some w111, none, some w297, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w1541, some w503, some w2214, some w165, none, none, none, none,
  none, some w146, some w2078, some w1819, some w160, some w897, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, some w3855, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, some w2142, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w8407, none, none, some w1051,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group22_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361491887665, 0, 517983327265, 0, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517981943380, 581592879700, 0, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613537, 23211909921, 0, 32373957921, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  0, 0, 0, 0, 0, 0, 18630613539, 23211909651, 0,
  32369885715, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373957924, 36349554980, 40926122580, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32369742405, 36349554981, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774208391, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 2023117857,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023108900, 0, 0, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group22_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18047587865239, group22_pathWords56, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group22_pathWords56.checked 18047587865239 = true from checked_of_cells (cells := group22_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w24, some w1, some w3, some w137, none, some w603, none, some w110, some w13, none, none,
  none, some w2, some w136, none, none, none, none, some w12, none, none, none, some w25,
  some w744, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w2071, some w599, some w340, some w14, some w448, some w902, some w4355,
  some w80, some w1275, none, none, some w17, some w359, some w15, none, some w917, none, some w85, some w1349,
  none, none, none, some w1463, some w111, none, some w297, none, some w16, some w445, none, none,
  none, none, some w73, some w22, none, some w503, none, none, none, none, none, none,
  none, some w87, some w532, some w1188, none, none, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, some w4618, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4531, some w955,
  some w3509, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4534, some w14514, none, none, none,
  none, none, none, none, none, none, some w2586
]
private def group22_pathWords57 : PathTable 10 := ⟨#[
  0, 182946518065, 251665994785, 298089816865, 362514326305, 0, 517918177825, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157105, 15729124385, 18916942625, 23211909921, 27793175585, 32369885985, 36349555745,
  40926266145, 45507560225, 0, 0, 15729124674, 18916942610, 23211909906, 0, 32369885970,
  0, 40926266130, 45507560210, 0, 0, 0, 18916942355, 23211909651, 0,
  32369885715, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36349554980, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 43774142855, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 982930465, 1164550945, 1416209185, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164550675, 1416208915,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452945700
]⟩

private def group22_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18047587869239, group22_pathWords57, 3, [0, 2, 3, 4]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group22_pathWords57.checked 18047587869239 = true from checked_of_cells (cells := group22_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w24, some w5879, some w3, some w137, none, some w603, none, some w110, some w13, none, none,
  none, some w2, some w136, none, none, none, none, some w12, none, none, none, some w25,
  some w744, none, none, none, none, none, none, none, none, none, some w77, some w490,
  some w5071, some w3193, none, none, none, none, none, none, none, some w66, some w1405, some w416,
  none, none, none, none, none, none, none, none, some w4852, none, none, none,
  none, none, none, none, none, none, none, some w5342, none, some w32344, none, none,
  none, none, none, none, none, none, some w5351, none, none, none, none, none,
  none, none, none, none, none, some w5364, none, none, none, none, none, none,
  none, none, none, none, none, some w2071, some w2439, some w340, some w14, none, some w902, some w526,
  some w80, some w1275, none, none, some w11253, some w359, some w15, none, some w917, none, some w85, some w1349,
  none, none, none, some w1463, some w111, none, none, none, none, none, none, none,
  none, none, some w264, some w168, some w7887, some w1520, none, none, none, none, none, none,
  none, some w752, some w1480, some w4792, none, none, none, none, none, none, none, none,
  some w1847, some w7922, none, none, none, none, none, none, none, none, none, some w1979,
  some w10283, some w8592, none, none, none, none, none, none, none, none, some w2171, some w8593,
  none, none, none, none, none, none, none, none, none, some w2396, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  some w3509, none, some w9126, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4965, none, some w3512, none, none, none,
  none, none, none, none, none, none, some w12543
]
private def group22_pathWords58 : PathTable 10 := ⟨#[
  0, 182946518065, 228815575585, 298089816865, 362514326305, 0, 517918177825, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  517981943140, 581592814420, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 581592814405, 0, 0, 0, 0, 0, 0,
  0, 0, 517981943110, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129695335, 0, 696109001095, 0, 0,
  0, 0, 0, 0, 0, 0, 661982103160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696109000585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157105, 14067210785, 18916942625, 23211909921, 0, 32369885985, 36344969761,
  40926266145, 45507560225, 0, 0, 14300973474, 18916942610, 23211909906, 0, 32369885970,
  0, 40926266130, 45507560210, 0, 0, 0, 18916942355, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 31837000532, 36349550900, 0, 0, 0, 0, 0, 0,
  0, 27793170741, 31837000517, 36349550901, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871430, 36945605958, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605735, 41373881447, 43506755975, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877880, 43506812536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506755465, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 1416209185, 0, 2023113505,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452941620, 0, 1989812532, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1989812533
]⟩

private def group22_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18047587869479, group22_pathWords58, 3, [0, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group22_pathWords58.checked 18047587869479 = true from checked_of_cells (cells := group22_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w137, none, some w603, none, some w110, some w13, none, none,
  none, some w2, some w136, none, none, none, none, some w12, none, none, none, some w25,
  some w744, none, none, none, none, none, none, none, none, none, some w77, none,
  some w265, none, none, none, none, none, none, none, none, some w66, some w6555, some w416,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2071, some w2439, some w340, some w14, none, some w902, some w526,
  some w80, some w1275, none, none, some w183, some w359, some w15, none, some w917, none, some w85, some w1349,
  none, none, none, some w1463, some w111, none, none, none, none, none, none, none,
  none, none, some w264, some w168, some w1374, some w1520, none, none, none, none, none, none,
  none, some w308, some w1480, some w2755, none, none, none, none, none, none, none, none,
  some w1847, some w174, none, none, none, none, none, none, none, none, none, some w1979,
  some w167, some w8592, none, none, none, none, none, none, none, none, some w2171, some w161,
  none, none, none, none, none, none, none, none, none, some w2396, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  some w3509, none, some w9126, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4965, none, some w3512, none, none, none,
  none, none, none, none, none, none, some w11105
]
private def group22_pathWords59 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 362514326305, 0, 517918177825, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517981943365, 581592814405, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157105, 14067210785, 18916942625, 23211909921, 0, 32369885985, 36344969761,
  40926266145, 45507560225, 0, 0, 14049315234, 18916942610, 23211909906, 0, 32369885970,
  0, 40926266130, 45507560210, 0, 0, 0, 18916942355, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373880404, 36349550900, 0, 0, 0, 0, 0, 0,
  0, 27793171269, 31837000517, 36349551429, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871430, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605735, 41373877607, 43506755975, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877880, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506755465, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 1416209185, 0, 2023113505,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452941620, 0, 1989812532, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1989813061
]⟩

private def group22_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18047587873319, group22_pathWords59, 3, [0, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group22_pathWords59.checked 18047587873319 = true from checked_of_cells (cells := group22_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w994, some w603, some w6558, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  none, some w3193, none, some w4863, none, none, none, none, none, some w66, none, some w416,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w2208, some w14, some w5248, some w902, some w526,
  some w80, some w141, none, none, some w183, some w2246, some w15, some w1725, some w917, some w9283, some w85, some w142,
  none, none, none, some w158, some w111, none, none, none, none, none, none, none,
  none, none, some w264, some w168, some w7887, some w1520, some w1226, some w7411, none, none, none, none,
  none, some w752, some w1480, some w4792, none, some w6953, none, none, none, none, none, none,
  some w862, some w174, none, none, none, none, none, none, none, none, none, some w1053,
  some w167, some w6506, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, some w6832, none, some w955,
  none, none, none, none, none, some w1537, none, none, none, some w2109, none, none,
  none, none, none, some w4322, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3139
]
private def group22_pathWords60 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434923674145, 517918177825, 580698675745, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  0, 581592814420, 0, 696111371860, 0, 0, 0, 0, 0,
  444690731845, 0, 581592814405, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18632700705, 23211909921, 27170216481, 32369885985, 36344969761,
  40926266145, 45507564321, 0, 0, 14049315234, 18632700690, 23211909906, 27182729634, 32369885970,
  36293667234, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 31837000532, 36349550900, 41373890132, 43544778324, 0, 0, 0, 0,
  0, 27793170741, 31837000517, 36349550901, 0, 43506960741, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 43506821511, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714495025, 0, 1164550945, 0, 0, 0,
  0, 0, 2841985825, 0, 0, 0, 1164550930, 0, 0,
  0, 0, 0, 2841985810, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844222772
]⟩

private def group22_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18047587992359, group22_pathWords60, 3, [0, 1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group22_pathWords60.checked 18047587992359 = true from checked_of_cells (cells := group22_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w823, some w994, some w431, some w6558, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w72, some w426, none, some w705, none, none, none, none, none, some w66, none, some w416,
  none, some w154, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2208, some w14, none, some w902, some w1286,
  some w80, some w449, none, none, some w183, some w2246, some w15, some w1725, some w917, some w9283, some w85, some w204,
  none, none, none, some w158, some w111, none, some w2290, none, none, none, none, none,
  none, none, some w264, some w168, some w582, some w1520, some w1239, some w1196, none, none, none, none,
  none, some w308, some w12942, some w2755, some w1182, some w2128, none, none, none, none, none, none,
  some w336, some w174, none, none, none, none, none, none, none, none, none, some w5835,
  some w167, some w2763, none, none, none, none, none, none, none, none, some w6496, some w161,
  none, none, none, none, none, none, none, none, none, some w6166, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, some w3130, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w12552, some w7266, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230
]
private def group22_pathWords61 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361760323105, 434923674145, 517983196705, 580698675745, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517982987860, 591129704020, 0, 728117618260, 0, 0, 0, 0, 0,
  444690731845, 0, 581592814405, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18632700705, 23211909921, 0, 32369885985, 36946859553,
  40926266145, 45507564593, 0, 0, 14049315234, 18632700690, 23211909906, 27182729634, 32369885970,
  36293667234, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  32373892419, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373941844, 36349550900, 40922850900, 45507551540, 0, 0, 0, 0,
  0, 27793171269, 32369677125, 36349551429, 40926057285, 45507552069, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945941559, 41373877607, 43541424519, 0,
  0, 0, 0, 0, 0, 0, 0, 41379251064, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43592726409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 1985231393,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023104820, 2271846964, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671
]⟩

private def group22_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18047587994151, group22_pathWords61, 3, [0, 3, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group22_pathWords61.checked 18047587994151 = true from checked_of_cells (cells := group22_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w704, some w994, some w603, some w6558, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w265, some w426, none, some w4863, none, none, none, none, none, some w66, none, some w416,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2208, some w14, none, some w902, some w526,
  some w80, some w449, none, none, some w183, some w2246, some w15, some w1725, some w917, some w9283, some w85, some w204,
  none, none, none, some w158, some w111, none, none, none, none, none, none, none,
  none, none, some w264, some w168, some w1374, some w1520, some w1226, some w7411, none, none, none, none,
  none, some w308, some w1480, some w2755, none, some w6953, none, none, none, none, none, none,
  some w336, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, some w2763, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, some w3130, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3512, some w7266, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4973
]
private def group22_pathWords62 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361691126305, 434923674145, 517918177825, 580698675745, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 591129704020, 0, 696111371860, 0, 0, 0, 0, 0,
  444690731845, 0, 581592814405, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18632700705, 23211909921, 0, 32369885985, 36344969761,
  40926266145, 45507564593, 0, 0, 14049315234, 18632700690, 23211909906, 27182729634, 32369885970,
  36293667234, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373880404, 36349550900, 41373890132, 43544778324, 0, 0, 0, 0,
  0, 27793171269, 31837000517, 36349551429, 0, 43506960741, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43541424519, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 1985231393,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1989812532, 2271846964, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309100391
]⟩

private def group22_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18047587996199, group22_pathWords62, 3, [0, 3, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group22_pathWords62.checked 18047587996199 = true from checked_of_cells (cells := group22_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w30379, some w994, none, some w6558, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  some w744, none, none, none, none, none, none, none, none, none, some w77, none,
  none, some w426, none, some w4863, none, none, none, none, none, some w66, some w1405, some w416,
  none, some w32360, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2071, some w2439, some w2208, some w14959, some w11312, some w902, some w27669,
  some w80, some w1275, none, none, some w183, some w2246, some w14958, some w1725, some w917, some w9283, some w85, some w1349,
  none, none, none, some w1463, some w111, none, none, none, none, none, none, none,
  none, none, some w264, some w168, some w7880, some w1520, some w1226, some w7411, none, none, none, none,
  none, some w308, some w1480, some w2755, some w10285, some w29078, none, none, none, none, none, none,
  some w1847, some w174, none, none, none, none, none, none, none, none, none, some w1979,
  some w167, some w8592, none, none, none, none, none, none, none, none, some w2171, some w161,
  none, none, none, none, none, none, none, none, none, some w2396, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w9984, none, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2111
]
private def group22_pathWords63 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 370499164705, 434923674145, 0, 580698675745, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591129704020, 0, 696111371860, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 581592814405, 0, 696111371845, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157105, 14067210785, 18632700705, 22659232545, 26901781025, 32369885985, 36293745185,
  40926266145, 45507560225, 0, 0, 14049315234, 18632700690, 22659232530, 27182729634, 32369885970,
  36293667234, 40926266130, 45507560210, 0, 0, 0, 18916942355, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 30889645652, 36349550900, 41373890132, 43544778324, 0, 0, 0, 0,
  0, 27793171269, 31837000517, 36349551429, 41373890117, 43544778309, 0, 0, 0,
  0, 0, 0, 32373871430, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605735, 41373877607, 43506755975, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877880, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506755465, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1452831521, 0, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309100357
]⟩

private def group22_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17772710093351, group22_pathWords63, 3, [0, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group22_pathWords63.checked 17772710093351 = true from checked_of_cells (cells := group22_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch70 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group22_seed0, group22_seed1, group22_seed2, group22_seed3, group22_seed4, group22_seed5, group22_seed6, group22_seed7, group22_seed8, group22_seed9, group22_seed10, group22_seed11, group22_seed12, group22_seed13, group22_seed14, group22_seed15, group22_seed16, group22_seed17, group22_seed18, group22_seed19, group22_seed20, group22_seed21, group22_seed22, group22_seed23, group22_seed24, group22_seed25, group22_seed26, group22_seed27, group22_seed28, group22_seed29, group22_seed30, group22_seed31, group22_seed32, group22_seed33, group22_seed34, group22_seed35, group22_seed36, group22_seed37, group22_seed38, group22_seed39, group22_seed40, group22_seed41, group22_seed42, group22_seed43, group22_seed44, group22_seed45, group22_seed46, group22_seed47, group22_seed48, group22_seed49, group22_seed50, group22_seed51, group22_seed52, group22_seed53, group22_seed54, group22_seed55, group22_seed56, group22_seed57, group22_seed58, group22_seed59, group22_seed60, group22_seed61, group22_seed62, group22_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end
