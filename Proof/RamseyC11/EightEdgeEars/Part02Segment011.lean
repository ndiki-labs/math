module
import all RamseyC11.EightEdgeEars.Part01
import all RamseyC11.CliqueEarChecking

import all RamseyC11.EightEdgeEars.Part02Segment010


section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group21_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, some w84, none, none, some w3317, none, none, none,
  some w26, some w2, some w19433, some w83, some w977, none, some w3316, some w50, none, none, none, some w25,
  some w30461, some w322, some w1038, none, some w19757, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w694,
  some w834, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w202, some w2251, none, some w4353,
  some w28579, none, none, none, none, some w51, some w203, some w18396, some w1445, some w5012, some w124, some w88,
  none, none, none, some w158, some w1120, some w27032, some w1446, some w18593, some w123, some w93, none, none,
  none, none, some w563, some w82, none, none, some w1315, none, none, none, none, none,
  none, some w675, some w86, some w1422, some w5280, none, none, none, none, none, none, none,
  some w725, some w90, some w28570, none, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w23676, none, none, none,
  some w3516, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w17686
]
private def group21_pathWords0 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 434991899425, 0, 0, 654786863905,
  0, 0, 0, 251665994770, 298089816850, 372211401010, 434991899410, 517986402610, 0,
  654786863890, 728121033010, 0, 0, 0, 298089816595, 372211400995, 434991899155, 517986402595,
  0, 654786863635, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 22675039009, 27186993697, 0, 36311573281,
  40924178977, 0, 0, 0, 0, 18630613554, 22675038994, 28614017330, 32374150162,
  36311573266, 40926265650, 45507564562, 0, 0, 0, 18630613539, 22675038739, 28614017315,
  32374150163, 36311573011, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 0, 40926589460, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36350140741, 40926585157, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 40923902630, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1417060883,
  0, 0, 0, 2557911571, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2585872229
]⟩

private def group21_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20238021444111, group21_pathWords0, 3, [2, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group21_pathWords0.checked 20238021444111 = true from checked_of_cells (cells := group21_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w19435, some w84, some w713, none, some w3317, some w13, none, none,
  none, some w2, some w19434, some w83, some w712, none, some w3316, some w12, none, none, none, some w25,
  none, some w322, none, none, some w19757, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, none, some w967,
  some w1029, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w202, some w18398, some w5822, some w1287,
  some w80, some w449, none, none, some w183, some w51, some w203, some w18397, some w2335, some w1314, some w85, some w204,
  none, none, none, some w158, some w1120, some w1789, none, some w18593, some w28580, none, none, none,
  none, none, some w264, some w168, none, none, some w1524, none, none, none, none, none,
  none, some w308, some w169, some w1504, some w2394, none, none, none, none, none, none, none,
  some w336, some w174, some w28574, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w9978, none,
  none, none, some w3812, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w10044
]
private def group21_pathWords1 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 372211401505, 434991899425, 517986403105, 0, 654786863905,
  728121033505, 0, 0, 0, 298089816850, 372211401490, 434991899410, 517986403090, 0,
  654786863890, 728121033490, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 654786863635, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 591129692005, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 22675039009, 28614017825, 32374150193, 36950065953,
  40926266145, 45507564593, 0, 0, 14049315234, 18630613554, 22675038994, 28614017810, 32374150194,
  36950065938, 40926266130, 45507564594, 0, 0, 0, 18630613539, 22675038739, 27186993699,
  0, 36311573011, 40924178979, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 0, 40926585140, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36350071621, 40926585669, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40924025510, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1417061138, 0,
  0, 0, 2590327570, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557911877
]⟩

private def group21_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20238021444135, group21_pathWords1, 3, [1, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group21_pathWords1.checked 20238021444135 = true from checked_of_cells (cells := group21_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w19521, some w977, some w19714, none, some w50, none, none, none, none,
  none, some w19520, some w1038, some w19713, none, some w56, none, none, none, none, some w27, some w782,
  none, none, some w19760, none, none, none, none, none, none, some w31, none, none,
  some w834, none, none, none, none, none, none, none, some w34, some w906, some w31921, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4763, some w130, some w274, some w14, some w302, none, none,
  some w13106, none, none, none, some w1477, some w273, some w15, some w303, some w1445, some w18767, some w13105, some w88,
  none, none, none, none, none, some w27036, some w1446, some w18768, some w123, some w93, none, none,
  none, none, some w1582, some w82, none, some w27707, some w1315, none, none, none, none, none,
  none, some w239, some w86, some w1422, some w3546, none, none, none, none, none, none, none,
  some w232, some w90, some w3166, none, none, none, none, none, none, none, none, some w1552,
  some w113, none, none, none, none, none, none, none, none, none, some w1745, some w114,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, some w17512, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6857
]
private def group21_pathWords2 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 457824354610, 517986402610, 591203221810,
  0, 728121033010, 0, 0, 0, 0, 0, 457824354595, 517986402595,
  591203221795, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 654804922900, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 654802232230, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004609, 15729124673, 18648507169, 23211909921, 27238441761, 0, 0,
  40925307681, 0, 0, 0, 15729120274, 18648507154, 23211909906, 27238441746, 32374150162,
  36950201362, 40925307666, 45507564562, 0, 0, 0, 0, 0, 28614022163,
  32374150163, 36950201363, 40926265635, 45507564563, 0, 0, 0, 0, 23498207764,
  27793175060, 0, 36329632276, 40926589460, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36350140741, 40926589253, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41391572342, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 2270602002, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309166166
]⟩

private def group21_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582752783, group21_pathWords2, 3, [1, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group21_pathWords2.checked 20100582752783 = true from checked_of_cells (cells := group21_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, none, some w19523, some w713, some w19716, none, some w13, none, none,
  none, none, none, some w19522, some w712, some w19715, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w1162,
  none, none, some w19759, none, none, none, none, none, none, some w66, none, none,
  some w1029, none, none, none, none, none, none, none, some w74, some w1245, some w19758, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w1899, some w209, some w1282, some w9228, some w5822, some w1287,
  some w80, some w973, none, none, some w183, none, none, some w27037, some w2335, some w1314, some w85, some w993,
  none, none, none, some w1052, some w111, some w1121, none, none, some w15297, none, none, none,
  none, none, some w1599, some w168, none, some w18602, some w1524, none, none, none, none, none,
  none, some w308, some w169, some w1504, some w2394, none, none, none, none, none, none, none,
  some w336, some w174, some w2762, none, none, none, none, none, none, none, none, some w1521,
  some w167, none, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1822, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w9110, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3957
]
private def group21_pathWords3 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 457824355105, 517986403105, 591203222305, 0,
  728121033505, 0, 0, 0, 0, 0, 457824355090, 517986403090, 591203222290,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 0, 654804918580, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 654802358950, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 14050433569, 18630613537, 23211909681, 27238441521, 32374150193, 36950065953,
  40926266145, 45507494689, 0, 0, 14049315234, 0, 0, 28614022194, 32374150194,
  36950065938, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  0, 0, 40925307411, 0, 0, 0, 0, 0, 23498203444,
  27793170740, 0, 36329627956, 40926585140, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36350071621, 40926585669, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373877622, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1702402593, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309108822
]⟩

private def group21_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19963143799335, group21_pathWords3, 3, [0, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group21_pathWords3.checked 19963143799335 = true from checked_of_cells (cells := group21_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w390, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w215, none, none, none, none, none, none, some w4, some w3709, none,
  some w3443, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w3570, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4132, some w4765, some w2969, some w14, some w2747, some w4787, some w1523,
  some w5841, some w283, none, none, some w17, some w2968, some w15, none, none, none, some w267, none,
  none, none, none, some w158, some w111, none, some w1271, some w512, some w16, some w92, none, none,
  none, none, some w4332, some w22, some w4786, none, some w4616, some w1130, none, none, none, none,
  none, some w4578, some w21, some w618, some w5573, some w4384, none, none, none, none, none, none,
  some w96, some w23, none, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w4378, some w37,
  none, none, none, none, none, none, none, none, none, some w4180, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w5213, none, some w6418, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2113
]
private def group21_pathWords4 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517986402865, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 661982312020, 0, 0, 0, 0, 0, 0,
  444690797125, 509650080325, 0, 663161606725, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 663123792775, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754548273, 15194280993, 18633818913, 23211909921, 27181881393, 32273486881, 36950065713,
  40863421473, 43896951841, 0, 0, 15729124674, 18633818898, 23211909906, 0, 0,
  0, 41398265154, 0, 0, 0, 0, 18630613539, 23211909651, 0,
  32374150179, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23263195428,
  27793174820, 31853130020, 0, 41447600420, 43507021396, 0, 0, 0, 0,
  0, 28613743173, 32373936709, 36350136901, 41447600709, 44686316101, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41445237048, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44648502153, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1990820641,
  0, 2590475041, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553431399
]⟩

private def group21_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20238029570583, group21_pathWords4, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group21_pathWords4.checked 20238029570583 = true from checked_of_cells (cells := group21_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, none, none, some w713, none, some w32278, some w13, none, none,
  none, none, none, none, some w712, none, some w32277, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w633, none, none, none, none, none, none, none, none, some w66, none, none,
  some w1029, none, none, none, none, none, none, none, some w74, none, some w812, none,
  none, none, none, none, none, none, none, some w81, some w31864, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w25892, some w25943, some w209, some w1282, some w27021, some w12911, some w1287,
  some w80, some w29573, none, none, some w183, none, none, some w27020, some w2335, some w1314, some w85, some w29572,
  none, none, none, some w26196, some w111, none, some w1158, none, none, none, none, none,
  none, none, some w26544, some w1571, some w27321, none, some w28520, none, none, none, none, none,
  none, some w308, some w169, some w1504, some w2394, none, none, none, none, none, none, none,
  some w336, some w174, some w3287, some w1793, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, some w6833, none, none,
  none, none, none, none, some w2283, some w1538, none, none, none, none, none, none,
  none, none, some w3812, some w3519, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4124
]
private def group21_pathWords5 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 0, 517986403105, 0, 663161750305,
  728121033505, 0, 0, 0, 0, 0, 0, 517986403090, 0,
  663161750290, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  508292636980, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 654247537255, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11382838321, 14051404321, 18630613537, 23211909681, 28613886753, 31768289841, 36950065953,
  40926266145, 44686459681, 0, 0, 14049315234, 0, 0, 28613886738, 32374150194,
  36950065938, 40926266130, 44686459666, 0, 0, 0, 18664038931, 23211909651, 0,
  31768289811, 0, 0, 0, 0, 0, 0, 0, 23746715956,
  27256299828, 32303096116, 0, 40893030708, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36350071621, 40926585669, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41376045174, 43506751606, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714626097, 0, 0, 0, 0, 0,
  0, 2590327585, 2844082977, 0, 0, 0, 0, 0, 0,
  0, 0, 2590327570, 2844082962, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719171977
]⟩

private def group21_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19963176829479, group21_pathWords5, 3, [0, 1, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group21_pathWords5.checked 19963176829479 = true from checked_of_cells (cells := group21_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w30315, none, some w713, some w1733, none, some w13, none, none,
  none, none, some w30314, none, some w712, some w3308, none, some w12, none, none, none, some w25,
  none, none, some w31066, none, none, some w1495, none, none, none, none, some w77, none,
  some w10416, none, none, some w5367, none, none, none, none, none, some w66, none, some w31449,
  some w1029, some w32712, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w32704, none, none,
  none, none, none, none, none, none, some w94, some w1406, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2591, none, some w209, some w1282, none, some w5822, some w1287,
  some w80, some w449, none, none, some w1898, some w683, none, none, some w2335, some w1314, some w85, some w204,
  none, none, none, some w678, some w111, none, none, some w27885, none, none, none, none,
  none, none, some w2593, some w168, some w15107, some w27811, some w1524, some w29574, none, none, none, none,
  none, some w3393, some w169, some w1504, some w2394, some w29577, none, none, none, none, none, none,
  some w3400, some w174, none, none, none, none, none, none, none, none, none, some w2811,
  some w167, some w2349, none, none, none, none, none, none, none, none, some w2761, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w11126, none, some w2588, none, none, none, none, none, none,
  none, none, none, some w1595
]
private def group21_pathWords6 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 361627023505, 0, 517986403105, 581519485585, 0,
  728121033505, 0, 0, 0, 0, 361609328290, 0, 517986403090, 581519481250,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 517831550275,
  0, 0, 696213005635, 0, 0, 0, 0, 371390554420, 0,
  517832091220, 0, 0, 696616777300, 0, 0, 0, 0, 0,
  444690731845, 0, 581608481605, 654825362245, 714987348805, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 714377140615, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 726154892920, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9468016785, 0, 18630613537, 23211909681, 0, 32374150193, 36950065953,
  40926266145, 45507564593, 0, 0, 14049315090, 18630611250, 0, 0, 32374150194,
  36950065938, 40926266130, 45507564594, 0, 0, 0, 18630611235, 23211909651, 0,
  0, 36795213123, 0, 0, 0, 0, 0, 0, 23211872820,
  27793170740, 32364471892, 36350530100, 40926585140, 44686709300, 0, 0, 0, 0,
  0, 27792581445, 32373871429, 36350071621, 40926585669, 44686709573, 0, 0, 0,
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
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2299741543, 0, 2719171943,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2721339000
]⟩

private def group21_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19963411710503, group21_pathWords6, 3, [6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group21_pathWords6.checked 19963411710503 = true from checked_of_cells (cells := group21_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells7 : List (Option (WordWitness 10)) := [
  none, none, some w166, some w697, none, none, some w31079, none, none, some w2469, none, none,
  some w5600, none, some w30277, none, some w977, some w2999, none, some w50, none, none, none, some w25,
  some w30274, none, some w1038, some w2837, none, some w56, none, none, none, none, some w5058, none,
  some w5333, none, none, some w419, none, none, none, none, none, some w4841, none, some w13374,
  some w19768, some w13471, none, none, none, none, none, none, some w4853, none, none, none,
  none, none, none, none, none, none, none, some w4856, none, some w15733, none, none,
  none, none, none, none, none, none, some w5352, some w446, none, none, none, none,
  none, none, none, none, none, some w5629, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, none, some w116, some w1282, none, none, some w27927,
  none, none, none, none, some w613, some w121, none, none, some w1445, some w2341, some w124, some w88,
  none, none, none, some w158, some w111, none, some w1446, some w1946, some w123, some w93, none, none,
  none, none, some w656, some w5537, some w9269, some w15189, some w18900, some w13202, none, none, none, none,
  none, some w773, some w15085, some w18636, some w5280, some w19170, none, none, none, none, none, none,
  some w832, some w5834, none, none, none, none, none, none, none, none, none, some w870,
  some w6495, some w795, none, none, none, none, none, none, none, none, some w972, some w6508,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w8418, none, some w14742, none, none, none, none, none, none,
  none, none, none, some w2529
]
private def group21_pathWords7 : PathTable 10 := ⟨#[
  0, 0, 217592587585, 298089816625, 0, 0, 517865104705, 0, 0,
  696749876545, 0, 0, 211617810850, 0, 361106011810, 0, 517986402610, 581519358370,
  0, 728121033010, 0, 0, 0, 298089816595, 361090152595, 0, 517986402595,
  581519354515, 0, 728121032995, 0, 0, 0, 0, 371390554900, 0,
  517863548500, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690739525, 0, 581608612165, 654825369925, 714987479365, 0, 0, 0, 0,
  0, 0, 517982065750, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591131657575, 0, 714375051655, 0, 0,
  0, 0, 0, 0, 0, 0, 662013499000, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696611334025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 0, 18630611745, 23211909681, 0, 0, 36828767553,
  0, 0, 0, 0, 15442793490, 18630611730, 0, 0, 32374150162,
  36950065458, 40926265650, 45507564562, 0, 0, 0, 18630613539, 23211909651, 0,
  32374150163, 36950065443, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793171220, 32366569044, 36350538260, 40926585620, 44686717460, 0, 0, 0, 0,
  0, 27792712005, 31852798277, 36350079301, 40926585157, 44686717253, 0, 0, 0,
  0, 0, 0, 32366531670, 36945728598, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41375843687, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43538208376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2301707623, 0, 2721138023,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2719241848
]⟩

private def group21_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19964217016847, group21_pathWords7, 3, [6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group21_pathWords7.checked 19964217016847 = true from checked_of_cells (cells := group21_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w30311, none, some w4851, some w1592, some w614, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  some w5333, none, none, some w419, none, none, none, none, none, some w4, none, some w4031,
  some w263, some w4040, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w4211, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14, none, none, some w7372,
  some w79, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w618, some w1240, some w6178, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1106, none, none, some w11123, some w1759, some w6079, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, some w17676, some w10058, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1991, some w427, none, none, none, none, none, none, none, none,
  none, some w6078
]
private def group21_pathWords8 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361488681265, 0, 517873226785, 581519452465, 654820256305,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517863548500, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690797125, 0, 581608608325, 654825427525, 714987475525, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 714376034695, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 23211909921, 0, 0, 36836889633,
  40926265905, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 36350136901, 40926589509, 44686717509, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450742561, 0, 0,
  2271908641, 2557911841, 2792919841, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 2557911621, 2721679205, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2468632184,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2790531385
]⟩

private def group21_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20239094923799, group21_pathWords8, 2, [0, 4, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group21_pathWords8.checked 20239094923799 = true from checked_of_cells (cells := group21_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, some w3553, none, some w3432, some w70, none, none, none, none,
  some w26, some w2, some w3552, none, some w3431, some w69, some w228, some w50, none, none, none, some w25,
  some w19397, none, some w19579, some w255, some w227, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w31086, none,
  some w834, some w825, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w6099, some w14, none, some w320, some w5274,
  none, none, none, none, some w18063, some w6098, some w15, some w10156, some w328, some w5273, some w124, some w88,
  none, none, none, some w18156, some w111, some w9237, some w1432, some w18680, some w123, some w93, none, none,
  none, none, some w563, some w82, none, none, some w1315, none, none, none, none, none,
  none, some w675, some w86, some w1422, some w5280, some w5855, none, none, none, none, none, none,
  some w725, some w90, none, some w1770, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w8387, none, none, none,
  some w24584, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w24573
]
private def group21_pathWords9 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 363335164705, 0, 517884781345, 581519909665, 0,
  0, 0, 0, 251665994770, 298089816850, 363335164690, 0, 517884781330, 581519909650,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 363335164435, 0, 517884781075,
  581519909395, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517880359525, 0, 654825431365, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 19737781025, 23211909921, 0, 31764095777, 36848444193,
  0, 0, 0, 0, 15677821970, 19737781010, 23211909906, 27792774050, 31764095762,
  36848444178, 40926265650, 45507564562, 0, 0, 0, 19737780755, 23211909651, 27792773795,
  31764095507, 36848443923, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 0, 40926589460, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36350140741, 40926585157, 43508139877, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 43789883510, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1450742803,
  0, 0, 0, 2488705555, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2484284005
]⟩

private def group21_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20240168665615, group21_pathWords9, 3, [2, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group21_pathWords9.checked 20240168665615 = true from checked_of_cells (cells := group21_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w3553, none, some w713, some w70, some w110, some w13, none, none,
  none, some w2, some w3552, none, some w712, some w69, none, some w12, none, none, none, some w25,
  some w19397, none, some w19579, some w255, none, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, some w31087, none,
  some w1029, some w1151, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w25893, some w25956, some w6099, some w1156, some w5812, some w320, some w1287,
  some w80, some w19172, none, none, some w183, some w6098, some w1174, none, some w328, some w1314, some w85, some w19171,
  none, none, none, some w18156, some w111, none, some w1432, some w18680, none, none, none, none,
  none, none, some w264, some w168, none, none, some w1524, none, none, none, none, none,
  none, some w308, some w169, some w1504, some w2394, some w3683, none, none, none, none, none, none,
  some w336, some w174, none, some w2818, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w17331, none, none, none, none, some w25373, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w5504
]
private def group21_pathWords10 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 363335164705, 0, 517986403105, 581519909665, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 363335164690, 0, 517986403090, 581519909650,
  0, 728121033490, 0, 0, 0, 298089816595, 363335164435, 0, 517884781075,
  581519909395, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517882325605, 0, 654825362245, 696108287845, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11382854705, 14118513185, 19737781025, 23211885345, 27792783905, 31764095777, 36950065953,
  40926266145, 44686721825, 0, 0, 14049315234, 19737781010, 23211885330, 0, 31764095762,
  36950065938, 40926266130, 44686721810, 0, 0, 0, 19737780755, 23211909651, 0,
  31764095507, 36848443923, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 0, 40926585140, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36350071621, 40926585669, 43541694309, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 43506767990, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1453933345, 0, 0,
  0, 0, 2792920113, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2739504997
]⟩

private def group21_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20240168665639, group21_pathWords10, 3, [0, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group21_pathWords10.checked 20240168665639 = true from checked_of_cells (cells := group21_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3179, none, none, none, none, none, none, none, none,
  some w26, some w3178, none, some w3868, some w977, some w9452, some w228, some w50, none, none, none, some w15516,
  none, some w4022, some w1038, some w19654, some w227, some w56, none, none, none, none, some w9424, none,
  some w11696, some w689, none, none, none, none, none, none, none, some w31, none, none,
  some w834, none, none, none, none, none, none, none, some w34, none, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w14928, some w5246, none, some w5547, some w350,
  none, none, none, none, none, some w7309, some w5245, some w1689, some w6125, some w360, some w124, some w88,
  none, none, none, some w14929, some w14987, some w1583, some w15115, some w1217, some w123, some w93, none, none,
  none, none, some w26570, some w82, some w1332, some w18692, some w1315, none, none, none, none, none,
  none, some w675, some w86, some w1422, some w5280, none, none, none, none, none, none, none,
  some w725, some w90, none, some w5574, none, none, none, none, none, none, none, some w781,
  some w113, some w2172, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w23553, none, none, none, some w24405,
  none, none, none, none, none, none, none, none, none, some w8416
]
private def group21_pathWords11 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298910655265, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298910655250, 0, 444685620130, 517986402610, 581608751410,
  654820250530, 728121033010, 0, 0, 0, 298910654995, 0, 444685619875, 517986402595,
  581608751395, 654820250275, 728121032995, 0, 0, 0, 0, 384523973140, 0,
  517902840340, 581525189140, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18681915937, 24032748321, 0, 32368927521, 36345324321,
  0, 0, 0, 0, 0, 18681915954, 24032748306, 27792851250, 32368927506,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 18681915939, 24032748051, 27792851235,
  32368927251, 36345324051, 40926265635, 45507564563, 0, 0, 0, 0, 24032748052,
  27793175060, 31769375252, 36866503188, 40926589460, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36350140741, 40926585157, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 43507882102, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43789867399, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1167619747, 0,
  0, 0, 2304156179, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271883796
]⟩

private def group21_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20242316149263, group21_pathWords11, 3, [2, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group21_pathWords11.checked 20242316149263 = true from checked_of_cells (cells := group21_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w24, some w19345, some w3179, none, some w1631, some w713, some w15637, some w110, some w13, none, none,
  none, some w3178, none, none, some w712, some w15636, none, some w12, none, none, none, some w15516,
  none, none, none, none, none, none, none, none, none, none, some w19441, none,
  some w19581, some w1092, none, none, none, none, none, none, none, some w66, none, none,
  some w1029, none, none, none, none, none, none, none, some w74, none, none, some w1304,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14928, some w5246, some w1025, some w15087, some w1287,
  some w80, some w449, none, none, some w18034, some w7309, some w5245, some w1043, some w15086, some w1314, some w85, some w204,
  none, none, none, some w14929, some w14987, none, some w15115, some w1217, none, none, none, none,
  none, none, some w18234, some w168, some w1791, some w18691, some w1524, none, none, none, none, none,
  none, some w308, some w169, some w1504, some w2394, none, none, none, none, none, none, none,
  some w336, some w174, none, some w3169, none, none, none, none, none, none, none, some w385,
  some w167, some w2450, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w14601, some w1021, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3958
]
private def group21_pathWords12 : PathTable 10 := ⟨#[
  0, 182946518065, 224840346145, 298910655265, 0, 444685629985, 517986403105, 581608751905, 654820260385,
  728121033505, 0, 0, 0, 298910655250, 0, 0, 517986403090, 581608751890,
  0, 728121033490, 0, 0, 0, 298910654995, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 384523968820, 0,
  517902836020, 581525184820, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 696108030070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18681915937, 24032748321, 27792851745, 31852938017, 36950065953,
  40926266145, 45507564593, 0, 0, 14052521634, 18681915954, 24032748306, 27792851730, 31852938002,
  36950065938, 40926266130, 45507564594, 0, 0, 0, 18681915939, 24032748051, 0,
  32368927251, 36345324051, 0, 0, 0, 0, 0, 0, 24032748084,
  27793170740, 31769370932, 36866498868, 40926585140, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36350071621, 40926585669, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 43541436534, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43506751879, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2023047954, 2271560466, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309178727
]⟩

private def group21_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20242316149287, group21_pathWords12, 3, [1, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group21_pathWords12.checked 20242316149287 = true from checked_of_cells (cells := group21_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w4842, some w390, none, some w152, some w11, none, none,
  none, some w2, none, none, none, none, some w151, none, none, none, none, some w3301,
  some w195, some w3560, some w205, none, some w31955, some w0, none, none, none, none, some w7, some w109,
  none, none, some w1801, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w5239, some w14, some w6115, some w749, some w290,
  some w28610, some w41, none, none, some w17, some w51, some w15, none, none, some w292, some w1201, none,
  none, none, none, some w5240, some w1024, some w554, some w5821, some w512, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w6132, some w639, none, none, none, none, none,
  none, some w146, some w21, some w618, some w2215, none, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1410, none, none, none, some w1759, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w8433
]
private def group21_pathWords13 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 444690879025, 517986402865, 0, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  654820287250, 0, 0, 0, 0, 320385470995, 371390562835, 444690878995, 517986402835,
  0, 654825509395, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 654825427540, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 20024091937, 23211909921, 27793179937, 32374150177, 36344996641,
  40926594337, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36344996626, 40926267954, 0, 0, 0, 0, 20024091939, 23211910179, 27793179155,
  32374018579, 36950065683, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36350136916, 40926589220, 0, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36350136901, 40926589221, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450744369, 0, 0,
  0, 2557911841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557911845
]⟩

private def group21_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20650338042519, group21_pathWords13, 3, [0, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group21_pathWords13.checked 20650338042519 = true from checked_of_cells (cells := group21_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w390, none, some w152, some w11, none, none,
  none, some w2, some w136, none, none, none, some w151, none, none, none, none, none,
  some w195, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w1764, some w749, some w290,
  some w4605, some w41, none, none, some w17, some w359, some w15, none, none, some w292, some w4604, none,
  none, none, none, none, some w1024, some w554, some w4155, some w512, some w16, some w445, none, none,
  none, none, some w73, some w22, none, none, some w639, none, none, none, none, none,
  none, some w87, some w21, some w618, some w1240, none, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1410, none, none, none, some w1759, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w7279
]
private def group21_pathWords14 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517986402865, 0, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27793179185, 32374150177, 36344996641,
  40926225185, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 0,
  36344996626, 40926225170, 0, 0, 0, 0, 0, 23211910179, 27793179155,
  32374145555, 36950065683, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 40926589220, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40926589509, 0, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450744369, 0, 0,
  0, 2557911841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2586911845
]⟩

private def group21_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20650338050583, group21_pathWords14, 3, [0, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group21_pathWords14.checked 20650338050583 = true from checked_of_cells (cells := group21_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w2689, some w390, some w2561, some w152, some w11, none, none,
  none, some w2, none, none, none, none, some w151, none, none, none, none, some w2155,
  some w195, some w2034, some w205, some w2045, none, some w0, none, none, none, none, some w7, none,
  none, some w97, some w3438, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, some w2266, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3968, some w14, some w3974, some w749, some w290,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, some w292, some w1201, none,
  none, none, none, some w6890, some w3145, some w554, some w1271, some w512, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w407, some w639, none, none, none, none, none,
  none, some w87, some w21, some w618, some w1240, none, none, none, none, none, none, none,
  some w96, some w23, some w8573, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7798, some w1759, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6863
]
private def group21_pathWords15 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 435043201585, 517986402865, 591167648305, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  654820287250, 0, 0, 0, 0, 298141118995, 371390562835, 435043201555, 517986402835,
  591167648275, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 654748919380, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654748918870, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18633819937, 23211909921, 27190200097, 32374150177, 36344996641,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36344996626, 40926267954, 0, 0, 0, 0, 18633819939, 22726341139, 27793179155,
  32374150179, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946736724, 40926589220, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40926589509, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40921965654, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2309379105, 2557911841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2590327416
]⟩

private def group21_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20650338107927, group21_pathWords15, 3, [0, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group21_pathWords15.checked 20650338107927 = true from checked_of_cells (cells := group21_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w2904, some w1, some w1776, some w415, some w1927, some w390, some w1752, some w152, some w11, none, none,
  none, some w1775, none, some w1926, none, some w1751, some w151, none, none, none, none, none,
  some w195, none, some w205, none, none, some w0, none, none, none, none, some w2995, none,
  none, none, none, none, none, none, none, none, none, some w2998, none, some w3088,
  some w263, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w2916, none, none, none, none,
  none, none, none, none, none, none, some w2923, none, none, none, none, none,
  none, none, none, none, none, some w2927, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9205, some w2250, some w1764, some w749, some w290,
  some w3167, some w41, none, none, some w17, some w5238, some w2331, some w7323, none, some w292, some w3290, none,
  none, none, none, none, some w1024, some w554, some w1271, some w512, some w16, some w92, none, none,
  none, none, some w7317, some w4579, none, some w4798, some w639, none, none, none, none, none,
  none, some w6911, some w21, some w618, some w5039, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w5560,
  some w4377, none, none, none, none, none, none, none, none, none, some w6161, some w4179,
  none, none, none, none, none, none, none, none, none, some w6963, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, some w2068, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w10051
]
private def group21_pathWords16 : PathTable 10 := ⟨#[
  0, 156072773425, 251665994785, 298141119265, 371390562865, 435043201825, 517986402865, 591167648545, 654820287265,
  728121033265, 0, 0, 0, 298141119250, 0, 435043201810, 0, 591167648530,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 372211396900, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  457824211525, 0, 591203078725, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591201050935, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 663123792760, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 714376034185,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18633819953, 22726341409, 27793179185, 32374150177, 36344996641,
  41411834657, 45507564577, 0, 0, 15729124674, 18633819954, 22726341394, 27190200114, 0,
  36344996626, 41411834642, 0, 0, 0, 0, 0, 23211910179, 27793179155,
  32374150179, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23263212324,
  28614013220, 0, 36950192420, 40926589220, 0, 0, 0, 0, 0,
  0, 28614013509, 32373936709, 36350136901, 41447264837, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36950065719, 41445237047, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41445237624, 44648502136,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44648511369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 2557678149, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2588021624
]⟩

private def group21_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20650338173463, group21_pathWords16, 3, [4, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group21_pathWords16.checked 20650338173463 = true from checked_of_cells (cells := group21_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, none, some w2180, none, some w2228, some w11, none, none,
  none, some w2, none, none, some w2179, none, some w2227, none, none, none, none, none,
  some w195, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w3709, none,
  some w3443, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w3570, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4132, some w4765, some w2969, some w26425, some w3829, some w4787, some w290,
  some w5841, some w3296, none, none, some w17, some w2968, some w26424, some w3828, some w5542, some w292, some w5037, some w3295,
  none, none, none, none, some w1024, some w554, some w1271, some w512, some w16, some w92, none, none,
  none, none, some w4332, some w22, some w4786, none, some w4616, none, none, none, none, none,
  none, some w4578, some w21, some w618, some w5573, some w4384, none, none, none, none, none, none,
  some w96, some w23, some w6158, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w4378, some w37,
  none, none, none, none, none, none, none, none, none, some w4180, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2113, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6874
]
private def group21_pathWords17 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 0, 508226536225, 0, 662589375265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508226536210, 0,
  662589375250, 0, 0, 0, 0, 0, 371390562835, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509650080325, 0, 663161606725, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 663123792775, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754548273, 15194280993, 18633818913, 22723134241, 27190199073, 32273486881, 36344996641,
  40863421473, 44114084641, 0, 0, 15729124674, 18633818898, 22723134226, 27190199058, 31764158514,
  36344996626, 41411835954, 44114084626, 0, 0, 0, 0, 23211910179, 27793179155,
  32374150179, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23263195428,
  27793174820, 31853130020, 0, 41447600420, 0, 0, 0, 0, 0,
  0, 28613743173, 32373936709, 36350136901, 41447600709, 44686316101, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41408346230, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41445237048, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44648502153, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553431399, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2790531977
]⟩

private def group21_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20650346430999, group21_pathWords17, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group21_pathWords17.checked 20650346430999 = true from checked_of_cells (cells := group21_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, none, some w132, none, some w152, some w11, none, none,
  none, some w2, none, none, some w131, none, some w151, none, none, none, none, none,
  some w195, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w2805, some w245, some w3982, some w290,
  some w4000, some w41, none, none, some w17, some w51, some w2884, some w258, some w3981, some w292, some w4173, none,
  none, none, none, none, some w4333, some w554, some w5005, some w512, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, some w639, none, none, none, none, none,
  none, some w87, some w21, some w618, some w1240, some w734, none, none, none, none, none, none,
  some w96, some w23, some w882, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1702, none, none, none, some w1759, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w24667
]
private def group21_pathWords18 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 0, 508224447265, 0, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211582241, 27188110113, 32285041441, 36344996641,
  40874976033, 45507564577, 0, 0, 15729124674, 18630613554, 23211582226, 27188110098, 32285041426,
  36344996626, 40874976018, 0, 0, 0, 0, 0, 23263199763, 27793179155,
  31853134355, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 40926589220, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40926589509, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590070, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1418306337, 0, 0,
  0, 2557911841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2554477157
]⟩

private def group21_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20650354819607, group21_pathWords18, 3, [0, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group21_pathWords18.checked 20650354819607 = true from checked_of_cells (cells := group21_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, none, some w390, none, some w152, some w11, none, none,
  none, some w2, none, none, none, none, some w151, none, none, none, none, none,
  some w195, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w1764, some w3399, some w290,
  some w3849, some w41, none, none, some w17, some w349, some w15, none, some w3664, some w292, some w3848, none,
  none, none, none, none, some w4991, some w554, some w5255, some w512, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, some w639, none, none, none, none, none,
  none, some w671, some w5258, some w618, some w5842, none, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1814, none, some w1759, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group21_pathWords19 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 0, 517986402865, 0, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27793179185, 32318464801, 36344996641,
  40908399393, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 32318464786,
  36344996626, 40908399378, 0, 0, 0, 0, 0, 23229776403, 27793179155,
  31819710995, 36950065683, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 40926589220, 0, 0, 0, 0, 0,
  0, 28078969413, 32323605061, 36350136901, 40913539653, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985258273,
  0, 2557911841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group21_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20650405151255, group21_pathWords19, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group21_pathWords19.checked 20650405151255 = true from checked_of_cells (cells := group21_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w19399, none, some w4851, some w2091, some w152, some w2620, none, none,
  none, some w2, some w19398, none, none, some w2090, some w151, some w2619, none, none, none, none,
  some w195, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w31077, some w4031,
  some w263, some w4040, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w4211, none, none,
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
  none, none, none, none, none, none, none, none, none, some w14446, none, none,
  none, none, none, some w11123, some w1759, some w6079, none, none, none, none, none, none,
  none, some w17524, some w2870, some w12687, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1991, some w427, none, none, none, none, none, none, none, none,
  none, some w6078
]
private def group21_pathWords20 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 363570172705, 0, 517873226785, 581519971105, 654820287265,
  705825379105, 0, 0, 0, 298089816850, 363570172690, 0, 0, 581519971090,
  654820287250, 705825379090, 0, 0, 0, 0, 371390562835, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517863524965, 581608608325, 654825427525, 714987475525, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 714376034695, 0, 0,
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
  0, 0, 0, 609659185, 0, 0, 0, 0, 0,
  2271908641, 2557911841, 2792919841, 0, 0, 0, 0, 0, 0,
  0, 2271908626, 2557911826, 2792919826, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2468632184,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2790531385
]⟩

private def group21_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20651411784215, group21_pathWords20, 2, [0, 1, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group21_pathWords20.checked 20651411784215 = true from checked_of_cells (cells := group21_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1713, none, some w3432, some w70, some w152, some w11, none, none,
  none, some w2, some w1712, none, some w3431, some w69, some w151, none, none, none, none, none,
  some w195, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w4639, none,
  some w263, some w178, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4980, some w6884, some w6099, some w14, some w3396, some w320, some w290,
  some w79, some w41, none, none, some w17, some w6098, some w15, some w3395, some w328, some w292, some w1201, none,
  none, none, none, none, some w280, some w554, some w1271, some w512, some w16, some w7424, none, none,
  none, none, some w73, some w22, none, none, some w639, none, none, none, none, none,
  none, some w87, some w21, some w618, some w1240, some w1168, none, none, none, none, none, none,
  some w96, some w23, none, some w918, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7798, some w11144, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17616
]
private def group21_pathWords21 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390194465, 0, 517884781345, 581519909665, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 371390194450, 0, 517884781330, 581519909650,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517881281125, 0, 654825427525, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9823545905, 15677821985, 19737781025, 23211909921, 27792810785, 31764095777, 36344996641,
  40926265905, 45507564577, 0, 0, 15729124674, 19737781010, 23211909906, 27792810770, 31764095762,
  36344996626, 40926267954, 0, 0, 0, 0, 0, 23211885075, 27793179155,
  32374150179, 36950065683, 40926265875, 44686721555, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 40926589220, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40926589509, 43793352549, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2309379105, 2488705825, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2485364344
]⟩

private def group21_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20652485526039, group21_pathWords21, 3, [0, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group21_pathWords21.checked 20652485526039 = true from checked_of_cells (cells := group21_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, none, some w2089, none, some w152, some w11, none, none,
  none, some w2, none, none, some w2088, none, some w151, none, none, none, none, none,
  some w195, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w3871, some w68,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w1764, some w749, some w290,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w10188, some w292, some w1201, none,
  none, none, none, none, some w1024, some w554, some w297, some w512, some w16, some w92, none, none,
  none, none, some w73, some w22, some w6471, some w503, some w639, none, none, none, none, none,
  none, some w87, some w532, some w618, some w1240, none, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1747, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w14527, none, some w1814, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2066
]
private def group21_pathWords22 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 0, 517918204705, 0, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517918204690, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517923344965, 581592879685, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27793179185, 32374150177, 36344996641,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32369887794,
  36344996626, 40926267954, 0, 0, 0, 0, 0, 23211910179, 27793179155,
  32369885715, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32370209060, 36349554980, 40926589220, 0, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36350136901, 40926589509, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793082759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1452950065, 0, 1985258273,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990398533
]⟩

private def group21_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20658927976983, group21_pathWords22, 3, [0, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group21_pathWords22.checked 20658927976983 = true from checked_of_cells (cells := group21_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, none, some w390, some w2093, some w152, some w11, none, none,
  none, some w2, none, none, none, some w2092, some w151, none, none, none, none, none,
  some w195, none, some w205, some w3000, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w3715,
  some w263, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w1764, some w749, some w290,
  some w3674, some w41, none, none, some w17, some w377, some w15, none, none, some w292, some w3673, none,
  none, none, none, none, some w6103, some w554, some w5010, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, some w8548, some w639, none, none, none, none, none,
  none, some w638, some w21, some w618, some w6938, none, none, none, none, none, none, none,
  some w693, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2280, none, none, none, some w1759, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14682
]
private def group21_pathWords23 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 0, 517986402865, 590395777825, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 590395777810,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 517986402835,
  582410912275, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 590400918085, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27793179185, 32374150177, 36344996641,
  40639963937, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 0,
  36344996626, 40639963922, 0, 0, 0, 0, 0, 23212999187, 27793179155,
  32655098387, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 36900057380, 40926589220, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36350136901, 40645104197, 0, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450812193, 0, 0,
  0, 2557911841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2540319301
]⟩

private def group21_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20667517911575, group21_pathWords23, 3, [0, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group21_pathWords23.checked 20667517911575 = true from checked_of_cells (cells := group21_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, some w6571, none, none, none,
  some w26, some w2, none, some w788, some w977, none, some w7488, some w50, none, none, none, some w476,
  none, some w731, some w1038, none, some w7487, some w56, none, none, none, none, some w27, some w5064,
  some w7464, none, some w550, some w580, none, none, none, none, none, some w31, none, none,
  some w834, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w11337, some w15129, some w27809,
  some w353, some w1037, none, none, none, some w51, some w15, some w1343, some w1445, some w2341, some w363, some w88,
  none, none, none, none, none, some w2749, some w3280, some w1946, some w28611, some w176, none, none,
  none, none, some w201, some w82, some w10195, some w997, some w1315, some w920, none, none, none, none,
  none, some w146, some w86, some w1422, some w2215, none, none, none, none, none, none, none,
  some w159, some w90, none, none, none, none, none, none, none, none, none, some w200,
  some w113, none, none, none, none, none, none, none, none, none, some w234, some w114,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1569, some w9122, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1865
]
private def group21_pathWords24 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 654825432385,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 517986402610, 0,
  654825570610, 728121033010, 0, 0, 0, 279800416675, 0, 444690940195, 517986402595,
  0, 654825570595, 728121032995, 0, 0, 0, 0, 371390558740, 444690932500,
  517986394900, 0, 654820651540, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27793183281, 32374149681, 36350141761,
  40926290721, 45507564081, 0, 0, 0, 18630613554, 23211909906, 27793183762, 32374150162,
  36950065458, 40926290706, 45507564562, 0, 0, 0, 0, 0, 27793183251,
  32374149651, 36950065443, 40926597651, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 32374149652, 36345360916, 40926589460, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 36350140741, 40926589221, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073428, 1985622548, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371350
]⟩

private def group21_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨21200093856399, group21_pathWords24, 3, [3, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group21_pathWords24.checked 21200093856399 = true from checked_of_cells (cells := group21_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w2904, some w19353, some w1776, none, some w231, some w390, none, some w3318, some w11, none, none,
  none, some w1775, none, none, none, none, none, none, none, none, none, none,
  none, some w63, some w205, none, some w1909, some w0, none, none, none, none, some w2995, some w3184,
  none, some w3087, none, none, none, none, none, none, none, some w2998, none, some w3088,
  none, none, none, none, none, none, none, none, none, some w3314, some w31905, some w91,
  none, none, none, none, none, none, none, some w2916, none, none, none, none,
  none, none, none, none, none, none, some w2923, none, none, none, none, none,
  none, none, none, none, none, some w2927, none, none, none, none, none, none,
  none, none, none, none, none, some w3967, some w3820, some w2248, some w2441, some w2388, some w749, some w2446,
  some w18904, some w41, none, none, some w18051, some w2247, some w2594, some w2495, none, some w2543, none, none,
  none, none, none, none, none, some w1321, some w424, some w512, some w16, some w92, none, none,
  none, none, some w3827, some w4579, none, some w4798, some w4006, none, none, none, none, none,
  none, some w6911, none, some w18766, some w5039, some w189, none, none, none, none, none, none,
  none, some w18752, some w181, some w523, none, none, none, none, none, none, none, some w3671,
  some w4377, none, none, none, none, none, none, none, none, none, some w4005, some w4179,
  none, none, none, none, none, none, none, none, none, some w4622, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w14565, none, none, some w6417, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w24709
]
private def group21_pathWords25 : PathTable 10 := ⟨#[
  0, 156072773425, 238532580385, 298141119265, 0, 444690940465, 517986402865, 0, 654825570865,
  728121033265, 0, 0, 0, 298141119250, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 517986402835,
  0, 654825570835, 728121033235, 0, 0, 0, 0, 372211396900, 436635906340,
  0, 591185522980, 0, 0, 0, 0, 0, 0, 0,
  457824211525, 0, 591203078725, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 591183090550, 654765606310, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591201050935, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 663123792760, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 714376034185,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9758672689, 14908281889, 18699809569, 23263212321, 27289744161, 32374150177, 36949095201,
  40926598177, 45507564577, 0, 0, 14908286274, 18699809554, 23263212306, 27289744146, 0,
  36949095186, 0, 0, 0, 0, 0, 0, 0, 27793183779,
  32374080019, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 24319045924,
  28614013220, 0, 36950192420, 41429709092, 0, 0, 0, 0, 0,
  0, 28614013509, 0, 36950192709, 41447264837, 45507351109, 0, 0, 0,
  0, 0, 0, 0, 36948943734, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36948943159, 41445237047, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41427276664, 44648502136,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44361136009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1788375841, 0,
  0, 2589356833, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2557682774
]⟩

private def group21_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20925216080407, group21_pathWords25, 3, [0, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group21_pathWords25.checked 20925216080407 = true from checked_of_cells (cells := group21_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w4838, some w84, some w390, some w2699, some w3317, some w11, none, none,
  none, some w2, none, some w83, none, none, some w3316, none, none, none, none, none,
  some w3423, some w63, some w205, some w572, some w1909, some w0, none, none, none, none, some w7, none,
  none, none, some w122, none, none, none, none, none, none, some w4, none, some w127,
  some w263, none, none, none, none, none, none, none, some w5, none, some w2095, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w202, some w987, some w749, some w4353,
  some w4805, some w41, none, none, some w17, some w51, some w203, some w692, none, some w5012, some w5029, none,
  none, none, none, none, some w6104, some w5814, some w424, some w512, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w502, some w639, none, none, none, none, none,
  none, some w87, some w21, some w618, some w1240, none, none, none, none, none, none, none,
  some w96, some w23, some w11482, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, some w8436, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1867
]
private def group21_pathWords26 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 372211401265, 434991899425, 517986402865, 591185527345, 654786863905,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  654786863890, 0, 0, 0, 0, 0, 372211401235, 444690940435, 517986402835,
  591185527315, 654825570835, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654783363670, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 22675039009, 27793183777, 32374150177, 36311573281,
  40924193569, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  36311573266, 40924193554, 0, 0, 0, 0, 0, 24319050259, 28614017555,
  32374080019, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36345360676, 40926589220, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40926589509, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40923970134, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 2586986341, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911864
]⟩

private def group21_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨21200094118423, group21_pathWords26, 3, [4, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group21_pathWords26.checked 21200094118423 = true from checked_of_cells (cells := group21_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, some w390, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, some w205, none, some w1909, some w0, none, none, none, none, some w7, none,
  some w384, none, some w210, none, none, none, none, none, none, some w4, some w3709, none,
  some w3443, none, none, none, none, none, none, none, some w5, none, some w690, none,
  none, none, none, none, none, none, none, some w6, some w31845, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w25784, some w4765, some w18116, some w14, some w7329, some w4342, some w1523,
  some w4007, some w283, none, none, some w17, some w18115, some w15, none, some w4785, none, some w4819, none,
  none, none, none, none, none, some w1321, some w424, some w512, some w16, some w92, none, none,
  none, none, some w26581, some w5252, some w4786, some w502, some w4616, some w5586, none, none, none, none,
  none, some w4578, some w21, some w618, some w5573, some w4384, none, none, none, none, none, none,
  some w96, some w23, some w7409, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w4378, some w37,
  none, none, none, none, none, none, none, none, none, some w4180, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2113, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6422
]
private def group21_pathWords27 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 517986402865, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 517986402835,
  0, 654825570835, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508326064420, 0, 662875681060, 0, 0, 0, 0, 0, 0,
  444690797125, 509650080325, 0, 663161606725, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662836426870, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 653659495015, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9758472241, 15194280993, 18696602401, 23211909921, 27786892321, 31770379041, 36950065713,
  41429730081, 43896951841, 0, 0, 15729124674, 18696602386, 23211909906, 0, 31770379026,
  0, 41429730066, 0, 0, 0, 0, 0, 0, 27793183779,
  32374080019, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 24267731236,
  27289727268, 31853130020, 36345360676, 41447600420, 44400390436, 0, 0, 0, 0,
  0, 28613743173, 32373936709, 36350136901, 41447600709, 44686316101, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41427286134, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41445237048, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44648502153, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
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

private def group21_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨21200102244887, group21_pathWords27, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group21_pathWords27.checked 21200102244887 = true from checked_of_cells (cells := group21_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, some w132, none, some w3318, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, some w63, some w205, none, some w1909, some w0, none, none, none, none, some w7, none,
  none, none, some w122, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w4420, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w9195, some w5232, some w5522, some w4330, some w4776, some w3982, some w1523,
  some w353, some w41, none, none, some w17, some w5800, some w4565, some w5809, some w3981, none, some w363, none,
  none, none, none, none, some w26583, some w5808, some w424, some w512, some w16, some w5587, none, none,
  none, none, some w73, some w22, none, some w502, some w639, none, none, none, none, none,
  none, some w87, some w21, some w618, some w1240, some w734, none, none, none, none, none, none,
  some w96, some w23, some w7937, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17228, none,
  none, none, none, none, some w5218, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2872
]
private def group21_pathWords28 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 508224447265, 0, 654825570865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 517986402835,
  0, 654825570835, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 653943612775, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9805650481, 15659926561, 19451454241, 22690571041, 27787633441, 32285041441, 36950065713,
  40926290721, 45507564577, 0, 0, 15729124674, 19451454226, 22690571026, 27787633426, 32285041426,
  0, 40926290706, 0, 0, 0, 0, 0, 24267735571, 27289731603,
  32374080019, 36950065683, 40926265875, 44400394771, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36345360676, 40926589220, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40926589509, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40871475798, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 979862561, 0, 0, 0, 0,
  0, 2554700577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2590327315
]⟩

private def group21_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨21200110633495, group21_pathWords28, 3, [0, 2, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group21_pathWords28.checked 21200110633495 = true from checked_of_cells (cells := group21_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, some w390, none, some w3318, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, some w205, none, some w1909, some w0, none, none, none, none, some w7, none,
  none, none, some w122, none, none, none, none, none, none, some w4, some w198, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w987, some w749, some w1523,
  some w353, some w41, none, none, some w17, some w349, some w15, none, none, none, some w363, none,
  none, none, none, none, none, some w3275, some w15105, some w512, some w16, some w392, none, none,
  none, none, some w510, some w22, some w3278, some w502, some w3543, none, none, none, none, none,
  none, some w671, some w5258, some w618, some w5842, none, none, none, none, none, none, none,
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
private def group21_pathWords29 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 517986402865, 0, 654825570865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 517986402835,
  0, 654825570835, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27793183777, 32374150177, 36950065713,
  40926290721, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 0,
  0, 40926290706, 0, 0, 0, 0, 0, 0, 28079112723,
  32323748371, 36950065683, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 32318828836, 36345360676, 40908763428, 0, 0, 0, 0, 0,
  0, 28078969413, 32323605061, 36350136901, 40913539653, 0, 0, 0, 0,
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

private def group21_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨21200160965143, group21_pathWords29, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group21_pathWords29.checked 21200160965143 = true from checked_of_cells (cells := group21_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3302, some w231, some w390, some w148, some w3318, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w30229,
  none, some w63, some w205, none, some w1909, some w0, none, none, none, none, some w7, some w2157,
  some w3189, none, some w122, some w135, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4135, some w4562, some w26218, some w14, some w987, some w749, some w1523,
  some w353, some w41, none, none, some w17, some w51, some w15, none, none, none, some w363, none,
  none, none, none, some w134, some w26586, some w1321, some w424, some w512, some w16, some w3070, none, none,
  none, none, some w73, some w22, some w6470, some w502, some w639, some w474, none, none, none, none,
  none, some w87, some w21, some w618, some w1240, some w588, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, none, none, none, some w7288, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7822
]
private def group21_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361473993265, 444690940465, 517986402865, 581519448625, 654825570865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 299145662995, 0, 444690940435, 517986402835,
  0, 654825570835, 728121033235, 0, 0, 0, 0, 371390558500, 444682287700,
  517846836820, 0, 654820651300, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147827761, 15659927841, 18696603937, 23211909921, 27793183777, 32374150177, 36950065713,
  40926290721, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 40926290706, 0, 0, 0, 0, 18630611475, 24267756051, 27793183779,
  32374080019, 36950065683, 40926265875, 44400415251, 0, 0, 0, 0, 23211909924,
  27793174820, 32365586004, 36345360676, 40926589220, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40926589509, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 0,
  0, 0, 2775025953, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2775025956
]⟩

private def group21_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨21200630727191, group21_pathWords30, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group21_pathWords30.checked 21200630727191 = true from checked_of_cells (cells := group21_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w30073, some w30162, some w30231, none, some w231, some w390, none, some w3318, some w11, none, none,
  none, some w30230, none, none, none, none, none, none, none, none, none, none,
  none, some w63, some w205, none, some w1909, some w0, none, none, none, none, some w30487, none,
  none, some w3566, none, some w3575, none, none, none, none, none, none, none, some w4031,
  none, some w4040, none, none, none, none, none, none, some w31075, none, none, some w3574,
  none, none, none, none, none, none, none, some w31514, none, some w4211, none, none,
  none, none, none, none, none, none, some w31779, some w89, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w26588, some w987, some w749, some w3841,
  some w18904, some w3687, none, none, some w26037, some w121, some w26587, none, none, some w3989, none, some w3857,
  none, none, none, none, none, some w1321, some w424, some w512, some w16, some w92, none, none,
  none, none, some w156, none, some w5004, some w6479, none, some w5864, none, none, none, none,
  none, some w191, some w5544, some w27816, none, some w6178, none, none, none, none, none, none,
  some w222, some w27915, none, some w7422, none, none, none, none, none, none, none, some w272,
  some w28297, some w187, none, none, none, none, none, none, none, none, some w347, some w8620,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24047, none, none, some w6079, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w12703
]
private def group21_pathWords31 : PathTable 10 := ⟨#[
  0, 156135557425, 247085028385, 299145663265, 0, 444690940465, 517986402865, 0, 654825570865,
  728121033265, 0, 0, 0, 299145663250, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 517986402835,
  0, 654825570835, 728121033235, 0, 0, 0, 0, 388284100900, 0,
  0, 581526171940, 0, 710406648100, 0, 0, 0, 0, 0,
  0, 0, 581608608325, 0, 714987475525, 0, 0, 0, 0,
  0, 0, 517863523750, 0, 0, 709778184310, 0, 0, 0,
  0, 0, 0, 0, 589234985575, 0, 714376034695, 0, 0,
  0, 0, 0, 0, 0, 0, 631666747000, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 24267756321, 27793183777, 32374150177, 36345385761,
  40926598177, 44400415521, 0, 0, 15442814274, 18630611730, 24267756306, 0, 0,
  36345385746, 0, 44400415506, 0, 0, 0, 0, 0, 27793183779,
  32374080019, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  0, 31770358052, 36350538020, 0, 44686717220, 0, 0, 0, 0,
  0, 27792708165, 31852794437, 36350538309, 0, 44686717509, 0, 0, 0,
  0, 0, 0, 32366470230, 36827186598, 0, 44361291894, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 39479171687, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 45418305144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985647393,
  0, 0, 2792919841, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2838644071
]⟩

private def group21_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20926289691159, group21_pathWords31, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group21_pathWords31.checked 20926289691159 = true from checked_of_cells (cells := group21_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w1677, some w1, some w517, some w3553, some w602, some w3432, some w70, some w3318, some w11, none, none,
  none, some w516, some w3552, some w601, some w3431, some w69, none, none, none, none, none, none,
  some w30488, some w63, some w205, some w945, some w1909, some w0, none, none, none, none, some w7, none,
  none, none, some w122, none, none, none, none, none, none, some w4, some w4639, none,
  some w263, some w178, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4980, some w6884, some w6099, some w14, some w987, some w4347, some w5274,
  some w353, some w41, none, none, some w17, some w6098, some w15, some w9238, some w4346, some w5273, some w363, none,
  none, none, none, none, some w280, some w1321, some w424, some w512, some w16, some w7424, none, none,
  none, none, some w73, some w22, none, some w502, some w639, none, none, none, none, none,
  none, some w87, some w21, some w618, some w1240, some w1168, none, none, none, none, none, none,
  some w96, some w23, none, some w918, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w10018, some w11144, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17616
]
private def group21_pathWords32 : PathTable 10 := ⟨#[
  0, 157176715825, 251665994785, 315804197665, 363335164705, 444684673825, 517884781345, 581519909665, 654825570865,
  728121033265, 0, 0, 0, 315804197650, 363335164690, 444684673810, 517884781330, 581519909650,
  0, 0, 0, 0, 0, 0, 388284105235, 444690940435, 517986402835,
  581526176275, 654825570835, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 517881281125, 0, 654825427525, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9823545905, 15677821985, 19737781025, 23211909921, 27793183777, 32367813409, 36848444193,
  40926290721, 45507564577, 0, 0, 15729124674, 19737781010, 23211909906, 27792792114, 32367813394,
  36848444178, 40926290706, 0, 0, 0, 0, 0, 23211885075, 27793183779,
  32374080019, 36950065683, 40926265875, 44686721555, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36345360676, 40926589220, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40926589509, 43793352549, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2303042337, 2488705825, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2485364344
]⟩

private def group21_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨21202241339927, group21_pathWords32, 3, [0, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group21_pathWords32.checked 21202241339927 = true from checked_of_cells (cells := group21_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, some w390, some w1457, some w3318, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, some w205, some w219, some w1909, some w0, none, none, none, none, some w7, none,
  some w513, none, some w122, none, none, none, none, none, none, some w4, some w3871, some w68,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w987, some w3983, some w7368,
  some w353, some w41, none, none, some w17, some w51, some w15, none, some w4154, none, some w363, none,
  none, none, none, none, none, some w1321, some w297, some w512, some w16, some w92, none, none,
  none, none, some w73, some w22, some w6471, some w502, some w639, none, none, none, none, none,
  none, some w87, some w532, some w618, some w1240, none, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1747, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, some w9127, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3807
]
private def group21_pathWords33 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 517986402865, 581593023025, 654825570865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 517986402835,
  581593022995, 654825570835, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517918568740, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 517923344965, 581592879685, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27793183777, 32369910561, 36349563937,
  40926290721, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32369910546,
  0, 40926290706, 0, 0, 0, 0, 0, 0, 27793183779,
  32369885715, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32370209060, 36345360676, 40926589220, 0, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36350136901, 40926589509, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793082759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 2023138081,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1985622308
]⟩

private def group21_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨21208683790871, group21_pathWords33, 3, [0, 3, 6]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group21_pathWords33.checked 21208683790871 = true from checked_of_cells (cells := group21_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, some w390, some w5339, some w3318, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, some w205, some w3000, some w1909, some w0, none, none, none, none, some w7, none,
  none, some w2912, some w122, none, none, none, none, none, none, some w4, none, some w3715,
  some w263, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w987, some w749, some w3993,
  some w353, some w41, none, none, some w17, some w377, some w15, none, none, some w3992, some w363, none,
  none, none, none, none, none, some w4337, some w5010, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, some w502, some w5023, none, none, none, none, none,
  none, some w638, some w21, some w618, some w6938, none, none, none, none, none, none, none,
  some w693, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w2659, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140
]
private def group21_pathWords34 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 517986402865, 582410912305, 654825570865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 517986402835,
  582410912275, 654825570835, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 590396141860, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 590400918085, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27793183777, 32374150177, 36899758881,
  40926290721, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 0,
  36899758866, 40926290706, 0, 0, 0, 0, 0, 0, 27810677267,
  32655098387, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 36345360676, 40640327972, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36350136901, 40645104197, 0, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2271585057, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262
]⟩

private def group21_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨21217273725463, group21_pathWords34, 3, [0, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group21_pathWords34.checked 21217273725463 = true from checked_of_cells (cells := group21_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w529, none, some w147, none, some w11, none, none,
  some w26, some w2, some w285, some w600, none, some w1028, none, some w50, none, none, none, some w476,
  none, none, none, some w28, none, some w0, none, none, none, none, some w27, some w109,
  none, some w6567, none, some w580, none, none, none, none, none, some w2997, none, none,
  none, none, none, none, none, none, none, none, some w3307, none, some w31961, none,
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
  none, none, none, none, none, none, none, none, none, some w4528, some w2654, some w996,
  none, none, none, none, none, some w1119, none, none, some w5763, some w3129, none, none,
  none, none, none, some w12691, none, none, none, some w23477, none, none, none, none,
  none, some w4759, none, none, none, none, none, none, none, none, none, some w10077
]
private def group21_pathWords35 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690801985, 0, 591218950705, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 444690797650, 0, 591218950450,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558740, 444690797140,
  0, 591218942740, 0, 728121025300, 0, 0, 0, 0, 0,
  444690797605, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982995030, 0, 654885077590, 0, 0, 0, 0,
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
  0, 0, 0, 609647153, 980833313, 1164419873, 0, 0, 0,
  0, 0, 2844222753, 0, 0, 980833298, 1164419858, 0, 0,
  0, 0, 0, 2808430898, 0, 0, 0, 1092970403, 0,
  0, 0, 0, 0, 2808431123, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2808423188
]⟩

private def group21_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605484191, group21_pathWords35, 2, [0, 1, 2, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group21_pathWords35.checked 22299605484191 = true from checked_of_cells (cells := group21_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w2683, none, some w3, none, some w989, none, some w76, none, some w13, none, none,
  some w26, some w2, some w824, some w600, none, some w75, none, some w12, none, none, none, some w476,
  none, none, none, some w1135, none, some w56, none, none, none, none, some w27, some w109,
  none, some w6567, none, some w580, none, none, none, none, none, some w2307, none, none,
  none, none, none, none, none, none, none, none, some w2456, none, some w31963, none,
  none, none, none, none, none, none, none, some w2458, none, none, none, none,
  none, none, none, none, none, none, some w2465, none, none, none, none, none,
  none, none, none, none, none, some w2470, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, none, some w1644, some w7933,
  some w80, some w1037, none, none, none, some w51, some w15, some w1845, some w1270, some w1903, some w85, some w88,
  none, none, none, none, none, none, none, some w2297, some w123, some w176, none, none,
  none, none, some w201, some w82, some w352, some w13059, some w1116, some w920, none, none, none, none,
  none, some w146, some w7357, none, some w28618, none, none, none, none, none, none, none,
  some w159, some w27853, some w2125, none, none, none, none, none, none, none, none, some w200,
  some w8587, none, none, none, none, none, none, none, none, none, some w234, some w7977,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, some w23348, none, some w996,
  none, none, none, none, none, some w2663, none, none, none, some w3129, none, none,
  none, none, none, some w6876, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w10077
]
private def group21_pathWords36 : PathTable 10 := ⟨#[
  0, 160650863425, 0, 298089816865, 0, 444690810145, 0, 591218950945, 0,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 444690797650, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 279800416675, 0, 0, 0,
  591218950435, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  0, 591218942740, 0, 728121025300, 0, 0, 0, 0, 0,
  444690809125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983179350, 0, 654885261910, 0, 0, 0, 0,
  0, 0, 0, 0, 591149475175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662298580600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701172639625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 0, 32373949729, 36951183921,
  40926266145, 45507564081, 0, 0, 0, 18630613554, 23211909906, 27793175570, 32373937234,
  36951184402, 40926266130, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 36951183891, 40926265635, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 32373936724, 36951183892, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373948709, 0, 40930328869, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36409971286, 40930316886, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41393661287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43823289976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 627548993, 0, 1164419873, 0, 0, 0,
  0, 0, 2808431393, 0, 0, 0, 1164419858, 0, 0,
  0, 0, 0, 2808431378, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2808423188
]⟩

private def group21_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605484207, group21_pathWords36, 3, [0, 1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group21_pathWords36.checked 22299605484207 = true from checked_of_cells (cells := group21_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w989, none, some w76, none, some w13, none, none,
  none, some w2, none, none, none, some w75, none, some w12, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w109,
  none, some w19723, none, some w1113, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w448, some w1644, some w837,
  some w80, some w41, none, none, some w17, some w51, some w15, some w1763, none, some w3283, some w85, some w204,
  none, none, none, some w522, none, none, none, some w2297, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w18773, some w1554, some w2175, none, none, none, none,
  none, some w146, some w21, none, some w583, none, none, none, none, none, none, none,
  some w159, some w471, some w2125, none, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, some w4528, none, some w996,
  none, none, none, none, none, some w2663, none, none, none, some w3129, none, none,
  none, none, none, some w6876, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1198
]
private def group21_pathWords37 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690810145, 0, 591218950945, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591218942260, 0, 728121024820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27793175585, 32373949729, 36951184417,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793175634, 0,
  36951184434, 40926266130, 45507564594, 0, 0, 0, 17807411619, 0, 0,
  0, 36951183891, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36951183924, 40926257460, 45507564084, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36409779286, 40930316886, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609647153, 0, 1164419873, 0, 0, 0,
  0, 0, 2808431393, 0, 0, 0, 1164419858, 0, 0,
  0, 0, 0, 2808431378, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844222756
]⟩

private def group21_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605484215, group21_pathWords37, 3, [0, 1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group21_pathWords37.checked 22299605484215 = true from checked_of_cells (cells := group21_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, none, some w147, none, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1026,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w2832,
  none, some w10440, none, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w4576, some w1690, some w837,
  some w79, some w41, none, none, some w436, some w51, some w15, some w3274, some w1413, some w7932, some w10277, some w1132,
  none, none, none, some w522, none, none, none, some w2297, some w16, some w176, none, none,
  none, none, some w73, some w22, some w6921, some w10252, some w1225, some w1131, none, none, none, none,
  none, some w400, some w21, none, some w583, none, none, none, none, none, none, none,
  some w479, some w471, some w6941, none, none, none, none, none, none, none, none, some w662,
  some w35, none, none, none, none, none, none, none, none, none, some w711, some w37,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2654, some w996,
  none, none, none, none, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w23492, none, none, none, none,
  none, some w4759, none, none, none, none, none, none, none, none, none, some w12689
]
private def group21_pathWords38 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 0, 591218950705, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 283826948515, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797860,
  0, 591218938660, 0, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27793175121, 32373941329, 36951184417,
  40926265905, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 27793174866, 32373937474,
  36951183666, 40930317634, 45507563826, 0, 0, 0, 17807411619, 0, 0,
  0, 36951183891, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373937444, 36951183652, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 0, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36409779286, 40930320726, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 980833313, 1164419873, 0, 0, 0,
  0, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1108699043, 0,
  0, 0, 0, 0, 2808431123, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2808419108
]⟩

private def group21_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605484247, group21_pathWords38, 3, [0, 2, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group21_pathWords38.checked 22299605484247 = true from checked_of_cells (cells := group21_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, some w8067, none, none, none,
  some w26, some w2, some w698, none, some w793, some w1028, some w9477, some w50, none, none, none, some w1360,
  some w609, none, none, some w1135, none, some w56, none, none, none, none, some w27, some w344,
  some w4026, some w31743, some w31962, some w5382, none, none, none, none, none, some w31, none, some w10439,
  none, some w800, none, none, none, none, none, none, some w34, none, some w978, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w436, some w51, some w15, none, none, none, none, some w88,
  none, none, none, some w1173, some w2073, none, none, none, none, some w93, none, none,
  none, none, some w201, none, none, none, none, some w1451, none, none, none, none,
  none, none, none, none, none, some w2304, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w5763, some w3129, some w829, none,
  none, none, none, some w1641, none, none, none, some w23516, some w23652, none, none, none,
  none, some w2115, none, none, none, none, some w9106, none, none, none, none, some w5514,
  none, none, none, none, none, none, none, none, none, some w6086
]
private def group21_pathWords39 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 654885152065,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 591218950450,
  654885078370, 728121033010, 0, 0, 0, 296661518755, 361086028195, 0, 0,
  591218950435, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  517983069460, 591218749780, 654885152020, 728120832340, 0, 0, 0, 0, 0,
  444690800965, 0, 591218749765, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654885131350, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15729124626, 18630613554, 23211909906, 0, 0,
  0, 0, 45507564562, 0, 0, 0, 17488644515, 21783611811, 0,
  0, 0, 0, 45507564563, 0, 0, 0, 0, 23211909908,
  0, 0, 0, 0, 45507552020, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 45507552021, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 980833298, 1164419858, 1450744370, 0,
  0, 0, 0, 2844222738, 0, 0, 0, 1158834083, 1410492323,
  0, 0, 0, 0, 2844221971, 0, 0, 0, 0,
  1450848788, 0, 0, 0, 0, 2844221972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844221973
]⟩

private def group21_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605486159, group21_pathWords39, 2, [1, 2, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group21_pathWords39.checked 22299605486159 = true from checked_of_cells (cells := group21_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w884, none, some w147, none, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1360,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w344,
  some w2182, some w10440, some w19772, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w1955, none, some w19771, none,
  none, none, none, none, none, none, none, some w1957, none, none, none, none,
  none, none, none, none, none, none, some w1958, none, none, none, none, none,
  none, none, none, none, none, some w1959, none, none, none, none, none, none,
  none, none, none, none, none, some w971, none, some w1310, some w14, none, some w1690, some w837,
  some w79, some w41, none, none, some w436, some w51, some w15, none, some w1413, some w7932, some w10277, some w1132,
  none, none, none, none, some w2073, none, none, some w9330, some w16, some w1251, none, none,
  none, none, some w73, some w22, some w895, some w10252, some w1225, some w1131, none, none, none, none,
  none, some w400, some w21, some w15248, some w583, some w2304, none, none, none, none, none, none,
  some w479, some w18645, some w6941, none, none, none, none, none, none, none, none, some w662,
  some w4815, none, none, none, none, none, none, none, none, none, some w711, some w4010,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, none, none, none, none, some w6423, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w12689
]
private def group21_pathWords40 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690801745, 0, 591218950705, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 296661518755, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  517983000100, 591218938660, 654885082660, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982999590, 0, 654885082150, 0, 0, 0, 0,
  0, 0, 0, 0, 591146599015, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662252562040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700436342665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 0, 17825307185, 23211909921, 0, 32373941329, 36951184417,
  40926265905, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 0, 32373937474,
  36951183666, 40930317634, 45507563826, 0, 0, 0, 0, 21783611811, 0,
  0, 36951183651, 40926265875, 45507563811, 0, 0, 0, 0, 23211909924,
  27793174820, 32373940564, 36951183652, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 36951171861, 40930316869, 45507552021, 0, 0, 0,
  0, 0, 0, 32373940566, 36409791526, 40930320726, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41390785127, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43777271416,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 0, 0,
  0, 0, 2808431153, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2808419108
]⟩

private def group21_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605486167, group21_pathWords40, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group21_pathWords40.checked 22299605486167 = true from checked_of_cells (cells := group21_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w2905, none, some w3, none, none, some w634, some w31744, some w8067, some w3205, none, none,
  some w26, some w2, some w698, some w477, some w793, some w1028, some w9477, some w50, none, none, none, none,
  some w609, none, none, some w1135, none, some w56, none, none, none, none, some w27, none,
  some w2909, some w7479, some w31966, some w397, none, none, none, none, none, some w31, none, some w10439,
  none, some w800, none, none, none, none, none, none, some w2772, none, some w31965, none,
  none, none, none, none, none, none, none, some w2915, none, none, none, none,
  none, none, none, none, none, none, some w2922, none, none, none, none, none,
  none, none, none, none, none, some w2925, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w2252, some w2751, some w1707,
  some w28619, some w141, none, none, none, some w51, some w15, none, some w851, some w1706, some w11490, some w142,
  none, none, none, some w1173, none, none, none, some w1744, some w123, some w93, none, none,
  none, none, some w201, some w82, some w582, some w27856, some w684, some w1451, none, none, none, none,
  none, some w239, some w86, some w7382, some w1726, some w919, none, none, none, none, none, none,
  some w232, some w27855, some w4606, none, none, none, none, none, none, none, none, some w268,
  some w4817, none, none, none, none, none, none, none, none, none, some w337, some w3685,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group21_pathWords41 : PathTable 10 := ⟨#[
  0, 165232129345, 0, 298089816865, 0, 0, 517983069505, 591218750785, 654885152065,
  728120833345, 0, 0, 251665994770, 298089816850, 361107130210, 444690813970, 517982995810, 591218950450,
  654885078370, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0,
  591218950435, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983265300, 591218946580, 654885347860, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 591218749765, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983256870, 0, 654885339430, 0, 0, 0, 0,
  0, 0, 0, 0, 591150715495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662318425720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701490161545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27793175873, 32373954081, 36951184161,
  40930334241, 45507564321, 0, 0, 0, 18630613554, 23211909906, 0, 32373953554,
  36951184146, 40930333714, 45507564306, 0, 0, 0, 17488644515, 0, 0,
  0, 36951184403, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373941844, 36410057236, 40926261780, 45507552020, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36951171381, 40930320709, 45507551541, 0, 0, 0,
  0, 0, 0, 32373937238, 36410048806, 40930317398, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41394901607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43843135096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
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
  0, 2735892361
]⟩

private def group21_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605486351, group21_pathWords41, 3, [8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group21_pathWords41.checked 22299605486351 = true from checked_of_cells (cells := group21_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w1558, some w147, some w13412, some w11, none, none,
  none, some w2, none, none, some w1117, none, some w11740, none, none, none, none, none,
  some w1252, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  some w401, none, some w6213, none, none, none, none, none, none, some w4, some w3561, some w11727,
  some w19773, some w1177, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1310, some w14, none, none, some w837,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, some w13002, none, none,
  none, none, none, some w2741, some w319, none, none, some w1159, some w16, some w92, none, none,
  none, none, some w73, some w22, some w3985, some w13058, some w18907, some w1506, none, none, none, none,
  none, some w87, some w21, some w13057, some w583, some w1676, none, none, none, none, none, none,
  some w96, some w471, some w1068, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4317, some w14794, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2486
]
private def group21_pathWords42 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983061345, 591218950705, 654885143905,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  654885086530, 0, 0, 0, 0, 0, 361337686435, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 0, 654885131860, 0, 0, 0, 0, 0, 0,
  444690797125, 517983003205, 591218684485, 654885085765, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 17825307185, 23211909921, 0, 0, 36951184417,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36409795906, 0, 0, 0, 0, 0, 17740302755, 22588918179, 0,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373937700, 36951167780, 40930317860, 45507547940, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36951167557, 40930316869, 45507547717, 0, 0, 0,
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
  0, 0, 0, 0, 0, 2557874757, 2808164933, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736875401
]⟩

private def group21_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605487127, group21_pathWords42, 3, [4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group21_pathWords42.checked 22299605487127 = true from checked_of_cells (cells := group21_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w59, some w147, some w388, some w11, none, none,
  some w26, some w2, some w285, none, some w422, some w1028, some w9478, some w50, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w8055,
  none, some w374, none, none, none, none, none, none, some w34, none, some w978, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w1249, some w1503, some w3162,
  some w79, some w41, none, none, some w17, some w51, some w15, some w1035, some w254, some w11427, some w124, some w88,
  none, none, none, none, none, none, none, some w1744, some w16, some w93, none, none,
  none, none, some w201, some w82, none, some w11458, none, some w546, none, none, none, none,
  none, some w239, some w86, some w28203, some w564, some w1274, none, none, none, none, none, none,
  some w232, some w1551, some w4606, none, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, none,
  none, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14795
]
private def group21_pathWords43 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 517983327265, 591218950705, 654885409825,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 517983327250, 591218950450,
  654885409810, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591218811205, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654885131350, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27793175105, 32373957953, 36410119201,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793174850, 32373957954,
  36410119186, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 36951184403, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36951175700, 0, 45507555860, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36951175493, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32373937238, 36409840726, 40930317398, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 0,
  0, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2808291653
]⟩

private def group21_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605488159, group21_pathWords43, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group21_pathWords43.checked 22299605488159 = true from checked_of_cells (cells := group21_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, some w19722, none, some w3333, none, none,
  some w26, some w2, none, some w600, some w422, some w1028, some w9478, some w50, none, none, none, some w476,
  none, none, none, some w1135, none, some w56, none, none, none, none, some w27, some w109,
  some w2692, some w6567, some w19774, some w580, none, none, none, none, none, some w31, none, some w8055,
  none, some w374, none, none, none, none, none, none, some w34, none, some w978, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, none, some w1673, some w7933,
  some w11492, some w1037, none, none, none, some w51, some w15, none, some w1270, some w11427, some w124, some w88,
  none, none, none, none, none, none, none, some w2297, some w123, some w176, none, none,
  none, none, some w201, some w82, some w352, some w11458, some w1116, some w546, none, none, none, none,
  none, some w146, some w86, some w7383, some w564, some w897, none, none, none, none, none, none,
  some w159, some w1551, some w2125, none, none, none, none, none, none, none, none, some w200,
  some w113, none, none, none, none, none, none, none, none, none, some w234, some w114,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3129, none, none,
  none, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w10077
]
private def group21_pathWords44 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 591218812225, 0,
  728120894785, 0, 0, 251665994770, 298089816850, 0, 444690797650, 517983327250, 591218950450,
  654885409810, 728121033010, 0, 0, 0, 279800416675, 0, 0, 0,
  591218950435, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  517983326740, 591218942740, 654885409300, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 591218811205, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654885131350, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 0, 32373957921, 36951183921,
  40930338081, 45507564081, 0, 0, 0, 18630613554, 23211909906, 0, 32373937234,
  36410119186, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 36951183891, 40926265635, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 32373936724, 36951175700, 40926257940, 45507555860, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 36951175461, 40926126405, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36409840726, 40930316886, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164419858, 0, 0,
  0, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2808423188
]⟩

private def group21_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605488271, group21_pathWords44, 3, [1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group21_pathWords44.checked 22299605488271 = true from checked_of_cells (cells := group21_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, some w8067, none, none, none,
  some w26, some w2, some w698, none, some w422, some w1028, some w9478, some w50, none, none, none, none,
  some w609, none, none, some w1135, none, some w56, none, none, none, none, some w27, none,
  some w72, none, some w746, none, none, none, none, none, none, some w31, some w2835, some w8055,
  some w31968, some w374, none, none, none, none, none, none, some w34, none, some w978, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, none, some w1503, some w11426,
  some w18911, none, none, none, none, some w51, some w15, none, none, some w11427, some w124, some w88,
  none, none, none, some w1173, none, none, none, some w1744, some w123, some w93, none, none,
  none, none, some w201, some w82, some w3401, some w11458, some w28620, some w546, none, none, none, none,
  none, some w239, some w86, some w27857, some w564, some w1359, none, none, none, none, none, none,
  some w232, some w1551, some w4606, none, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14715, some w14795, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group21_pathWords45 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 654885152065,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517983327250, 591218950450,
  654885409810, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0,
  591218950435, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 654885070420, 0, 0, 0, 0, 0, 0,
  444690800965, 517983314245, 591218811205, 654885396805, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654885131350, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 0, 32373957953, 36409861441,
  40930338113, 0, 0, 0, 0, 18630613554, 23211909906, 0, 0,
  36410119186, 40926265650, 45507564562, 0, 0, 0, 17488644515, 0, 0,
  0, 36951184403, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373957140, 36951175700, 40930337300, 45507555860, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36410106181, 40926126405, 45507551557, 0, 0, 0,
  0, 0, 0, 32373937238, 36409840726, 40930317398, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2587238725, 2808291653, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group21_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605490191, group21_pathWords45, 3, [4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group21_pathWords45.checked 22299605490191 = true from checked_of_cells (cells := group21_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w100, some w3873, some w31747, some w31967, some w2624, none, none,
  none, some w2, some w136, none, none, some w31746, none, some w2623, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, some w630, none, some w67, none, none, none, none, none, some w4, some w211, some w31745,
  some w2840, some w3012, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, none, some w340, some w14, none, none, none,
  none, some w141, none, none, none, some w359, some w15, none, none, none, none, some w142,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w73, none, none, none, none, some w365, none, none, none, none,
  none, none, none, none, none, some w4388, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4528, none, some w996,
  some w5767, none, none, none, none, some w25391, none, none, none, some w3129, some w9101, none,
  none, none, none, some w25390, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3258, none, none, none, none, some w5227,
  none, none, none, none, none, none, none, none, none, some w25388
]
private def group21_pathWords46 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 444690813985, 517983265825, 591218889505, 654885348385,
  728120972065, 0, 0, 0, 298089816850, 362514326290, 0, 0, 591218889490,
  0, 728120972050, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591218946340, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591218876725, 654885069925, 728120959285, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 0, 18916942625, 23211909921, 0, 0, 0,
  0, 45507564321, 0, 0, 0, 18916942610, 23211909906, 0, 0,
  0, 0, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909924,
  0, 0, 0, 0, 45507564324, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 45507559989, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609647153, 0, 1164419873, 1416078113, 0, 0,
  0, 0, 2808369953, 0, 0, 0, 1164419858, 1416078098, 0,
  0, 0, 0, 2808369938, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450848548, 0, 0, 0, 0, 2808426788, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2808357173
]⟩

private def group21_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605492503, group21_pathWords46, 2, [0, 1, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group21_pathWords46.checked 22299605492503 = true from checked_of_cells (cells := group21_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w137, none, some w634, none, some w8067, none, none, none,
  some w26, some w2, some w136, none, some w793, some w1028, some w9477, some w50, none, none, none, none,
  some w609, none, none, some w1135, none, some w56, none, none, none, none, some w27, none,
  some w72, none, some w746, none, none, none, none, none, none, some w31, some w1244, some w10439,
  some w8066, some w800, none, none, none, none, none, none, some w34, none, some w978, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2876, none, some w340, some w14, none, none, none,
  some w28617, none, none, none, none, some w359, some w15, none, none, none, some w124, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w201, none, none, none, some w5846, none, none, none, none, none,
  none, none, none, none, some w1726, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3051, none, some w996,
  some w5767, none, none, none, some w11163, none, none, none, none, some w3129, some w9101, none,
  none, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w9106, none, none, none, some w8434, none,
  none, none, none, none, none, none, none, none, some w4545
]
private def group21_pathWords47 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 362514326305, 0, 517983069505, 0, 654885152065,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 0, 517982995810, 591218950450,
  654885078370, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0,
  591218950435, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 654885070420, 0, 0, 0, 0, 0, 0,
  444690800965, 517982987845, 591218749765, 654885070405, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654885131350, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004865, 0, 18916942625, 23211909921, 0, 0, 0,
  40930321985, 0, 0, 0, 0, 18916942610, 23211909906, 0, 0,
  0, 40926265650, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909908,
  0, 0, 0, 40930322004, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 40930320709, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 645438001, 0, 1164419873, 1416078113, 0, 0,
  0, 2586993985, 0, 0, 0, 0, 1164419858, 1416078098, 0,
  0, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450848788, 0, 0, 0, 2558145044, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557878597
]⟩

private def group21_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605494287, group21_pathWords47, 2, [0, 1, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group21_pathWords47.checked 22299605494287 = true from checked_of_cells (cells := group21_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w59, some w147, some w388, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w118,
  some w2840, some w18, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, none, some w2211, some w3162,
  some w28621, some w41, none, none, some w17, some w359, some w15, none, some w254, none, some w3067, none,
  none, none, none, none, none, none, none, some w5561, some w16, some w445, none, none,
  none, none, some w73, some w22, none, some w2544, none, some w165, none, none, none, none,
  none, some w87, some w21, some w8562, some w160, some w475, none, none, none, none, none, none,
  some w321, some w471, some w4175, none, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5767, none, none, some w5495, some w2017, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2429, some w4121, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4756
]
private def group21_pathWords48 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983327265, 591218950705, 654885409825,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591218807365, 654885069925, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 0, 32373957665, 36410119201,
  40930337825, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 32373957954,
  0, 40930338114, 0, 0, 0, 0, 0, 0, 0,
  0, 36951179795, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36951175460, 0, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36951175749, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373936710, 36409779286, 40930316870, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416078113, 0, 0,
  2309448481, 2587251745, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2271416901, 2557882949, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586986104
]⟩

private def group21_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605496343, group21_pathWords48, 3, [0, 4, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group21_pathWords48.checked 22299605496343 = true from checked_of_cells (cells := group21_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w182, none, some w147, none, some w11, none, none,
  some w26, some w2, some w285, some w636, none, some w1028, none, some w50, none, none, none, none,
  none, some w458, none, some w28, none, some w0, none, none, none, none, some w27, none,
  none, some w97, none, none, none, none, none, none, none, some w31, none, some w4414,
  none, none, none, none, none, none, none, none, some w34, some w5622, some w978, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w1249, none, some w837,
  some w79, some w41, none, none, some w17, some w51, some w15, some w1035, none, some w1903, some w124, some w88,
  none, none, none, none, some w767, some w277, none, some w1744, some w16, some w93, none, none,
  none, none, some w201, some w82, none, some w407, some w343, none, none, none, none, none,
  none, some w239, some w86, some w7381, some w1726, some w929, none, none, none, none, none, none,
  some w232, some w1551, some w774, some w943, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1866, some w1165, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17699
]
private def group21_pathWords49 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 434906896945, 0, 591218950705, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 434886056050, 0, 591218950450,
  0, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591146526565, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591214613590, 654885131350, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27793175105, 0, 36951184417,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793174850, 0,
  36951184402, 40926265650, 45507564562, 0, 0, 0, 0, 22567946659, 27181681059,
  0, 36951184403, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36950913349, 40930320709, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36409840726, 40921928790, 45507286102, 0, 0,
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
  0, 0, 0, 0, 0, 0, 0, 0, 2586919544
]⟩

private def group21_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605549599, group21_pathWords49, 3, [5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group21_pathWords49.checked 22299605549599 = true from checked_of_cells (cells := group21_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w797, none, some w76, none, some w13, none, none,
  some w26, some w2, some w824, some w636, none, some w75, none, some w12, none, none, none, none,
  none, some w458, none, some w1135, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, none, none, none, none, none, none, some w31, none, some w4649,
  none, none, none, none, none, none, none, none, some w34, some w5622, some w978, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, none, none, some w9331,
  some w80, some w449, none, none, none, some w51, some w15, some w1845, none, some w1903, some w85, some w88,
  none, none, none, none, some w767, none, none, some w1744, some w123, some w93, none, none,
  none, none, some w201, some w82, none, some w407, some w343, none, none, none, none, none,
  none, some w239, some w86, some w7381, some w1726, some w929, none, none, none, none, none, none,
  some w232, some w1551, some w774, some w943, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23737, some w312,
  none, some w1021, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w11095, none, some w9133, none, none, none, none,
  none, none, none, none, none, some w1866
]
private def group21_pathWords50 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 434926880545, 0, 591218950945, 0,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 434886056050, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 0, 0, 434884807075, 0,
  591218950435, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591149475685, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591214613590, 654885131350, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 0, 0, 36951184433,
  40926266145, 45507564593, 0, 0, 0, 18630613554, 23211909906, 27793175570, 0,
  36951184402, 40926266130, 45507564562, 0, 0, 0, 0, 22567946659, 0,
  0, 36951184403, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36950913349, 40930320709, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36409840726, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450849298, 1737073426,
  0, 2271560466, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1738744133, 0, 2275615045, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2267223126
]⟩

private def group21_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605549615, group21_pathWords50, 3, [1, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group21_pathWords50.checked 22299605549615 = true from checked_of_cells (cells := group21_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, none, none, none,
  some w26, some w2, none, some w636, none, some w1028, none, some w50, none, none, none, none,
  none, some w458, none, some w1135, none, some w56, none, none, none, none, some w27, some w344,
  none, some w3311, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w5622, some w978, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w130, some w139, some w14, none, none, some w4359,
  some w1299, none, none, none, some w436, some w51, some w15, some w4145, none, some w1903, some w124, some w88,
  none, none, none, some w2742, some w767, some w2885, none, some w1744, some w123, some w93, none, none,
  none, none, some w201, some w82, some w895, some w28192, some w6502, some w9409, none, none, none, none,
  none, some w400, some w86, some w7381, some w1726, some w929, none, none, none, none, none, none,
  some w479, some w28193, some w6941, some w2903, none, none, none, none, none, none, none, some w662,
  some w113, none, none, none, none, none, none, none, none, none, some w711, some w114,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3129, none, some w312,
  none, some w17589, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1569, none, some w17585, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w24329
]
private def group21_pathWords51 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434886056050, 0, 591218950450,
  0, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  591218950435, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 591147787540, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591214613590, 654885131350, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 15729124673, 18630613553, 23211909921, 0, 0, 36946736721,
  41391973697, 0, 0, 0, 15729124626, 18630613554, 23211909906, 27132598386, 0,
  36951184402, 40926265650, 45507564562, 0, 0, 0, 18541414819, 22567946659, 27131349411,
  0, 36951184403, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373940564, 36950913364, 41391973652, 45507293524, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36950913349, 40930320709, 45507293509, 0, 0, 0,
  0, 0, 0, 32373940566, 36950913366, 40930320726, 45507293526, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164419858, 0, 1737073426,
  0, 2309448978, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073428, 0, 2309432084, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275615062
]⟩

private def group21_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605549647, group21_pathWords51, 3, [1, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group21_pathWords51.checked 22299605549647 = true from checked_of_cells (cells := group21_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, none, none, none,
  some w26, some w2, none, some w477, none, some w1028, none, some w50, none, none, none, none,
  none, some w458, none, some w1135, none, some w56, none, none, none, none, some w27, some w2831,
  none, some w7479, none, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w5622, some w978, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3522, some w130, some w1443, some w14, some w1688, none, some w1707,
  some w1299, some w141, none, none, none, some w51, some w15, none, some w851, some w1706, some w11490, some w142,
  none, none, none, none, some w767, none, none, some w1744, some w123, some w93, none, none,
  none, none, some w3652, some w82, none, some w10253, some w684, some w1276, none, none, none, none,
  none, some w239, some w86, some w7381, some w1726, some w929, none, none, none, none, none, none,
  some w232, some w10250, some w774, some w1195, none, none, none, none, none, none, none, some w3539,
  some w113, none, none, none, none, none, none, none, none, none, some w3851, some w114,
  none, none, none, none, none, none, none, none, none, some w4383, none, none,
  none, none, none, none, none, none, none, none, none, some w14443, none, some w996,
  none, none, none, some w24501, none, none, none, none, none, some w3129, none, none,
  none, some w17533, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4971
]
private def group21_pathWords52 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690813970, 0, 591218950450,
  0, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  591218950435, 0, 728121032995, 0, 0, 0, 0, 371390558740, 434774766100,
  0, 591218946580, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591214613590, 654885131350, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10613306689, 15729124673, 18583488289, 23211909921, 27173422881, 0, 36951184161,
  41391973697, 45507564321, 0, 0, 0, 18630613554, 23211909906, 0, 32373953554,
  36951184146, 40930333714, 45507564306, 0, 0, 0, 0, 22567946659, 0,
  0, 36951184403, 40926265635, 45507564563, 0, 0, 0, 0, 22457905684,
  27793175060, 0, 36951184148, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36950913349, 40930320709, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36950905686, 40921928790, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36946919719, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41394901624, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843135369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 598172993, 0, 1164419873, 0, 0, 0,
  2309449009, 0, 0, 0, 0, 0, 1164419858, 0, 0,
  0, 2275628050, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271556116
]⟩

private def group21_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605549839, group21_pathWords52, 3, [0, 1, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group21_pathWords52.checked 22299605549839 = true from checked_of_cells (cells := group21_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, none, none, none,
  some w26, some w2, some w730, some w636, none, some w1028, none, some w50, none, none, none, some w1952,
  none, some w458, none, some w1135, none, some w56, none, none, none, none, some w27, none,
  some w401, some w19718, some w6213, some w2570, none, none, none, none, none, some w31, none, some w3436,
  none, none, none, none, none, none, none, none, some w34, some w5622, some w978, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, none, none, none,
  some w1299, none, none, none, none, some w1540, some w15, none, none, some w1903, some w124, some w88,
  none, none, none, none, some w767, none, none, some w1744, some w123, some w93, none, none,
  none, none, some w201, some w82, some w2291, some w5276, some w3544, some w7433, none, none, none, none,
  none, some w239, some w86, some w7381, some w1726, some w929, none, none, none, none, none, none,
  some w232, some w1551, some w774, some w943, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3129, some w23656, none,
  none, some w894, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w9106, none, none, some w17585, none, none,
  none, none, none, none, none, none, none, some w9133
]
private def group21_pathWords53 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 434886056050, 0, 591218950450,
  0, 728121033010, 0, 0, 0, 297982724515, 0, 434884807075, 0,
  591218950435, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 591214614100, 654885131860, 728116696660, 0, 0, 0, 0, 0,
  444690800965, 0, 591147786565, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591214613590, 654885131350, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 0, 0, 0,
  41391973697, 0, 0, 0, 0, 17556871730, 23211909906, 0, 0,
  36951184402, 40926265650, 45507564562, 0, 0, 0, 0, 22567946659, 0,
  0, 36951184403, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373937748, 36946736660, 40921929300, 45507286612, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36950913349, 40930320709, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36409840726, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164419858, 1410759218, 0,
  0, 2271559986, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450848788, 0, 0, 2309432084, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2275615045
]⟩

private def group21_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605550607, group21_pathWords53, 3, [1, 3, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group21_pathWords53.checked 22299605550607 = true from checked_of_cells (cells := group21_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, some w19720, some w8067, some w4441, none, none,
  some w26, some w2, some w698, none, some w793, some w473, some w9477, some w50, none, none, none, none,
  some w609, none, none, some w1135, none, some w56, none, none, none, none, some w27, none,
  some w72, some w5902, some w746, some w705, none, none, none, none, none, some w31, none, some w3313,
  none, some w800, none, none, none, none, none, none, some w34, some w5623, some w978, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, none, none, some w11426,
  some w6146, none, none, none, none, some w51, some w15, none, none, some w1903, some w1091, some w88,
  none, none, none, some w1173, none, none, none, some w1744, some w123, some w93, none, none,
  none, none, some w201, some w82, some w582, some w5020, some w1239, some w1451, none, none, none, none,
  none, some w239, some w86, some w13056, some w1726, some w739, none, none, none, none, none, none,
  some w232, some w1551, some w761, some w1434, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group21_pathWords54 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 591215617345, 654885152065,
  728117699905, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 591152960530,
  654885078370, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0,
  591218950435, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 591215535700, 654885070420, 728117618260, 0, 0, 0, 0, 0,
  444690800965, 0, 591152947525, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 591215596630, 654885131350, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 0, 0, 36409861441,
  40922932545, 0, 0, 0, 0, 18630613554, 23211909906, 0, 0,
  36951184402, 41397146642, 45507564562, 0, 0, 0, 17488644515, 0, 0,
  0, 36951184403, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373941844, 36947059220, 40922850900, 45507552020, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36950974789, 40930320709, 45507354949, 0, 0, 0,
  0, 0, 0, 32373937238, 36409840726, 40922911830, 45507351638, 0, 0,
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
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group21_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605617167, group21_pathWords54, 3, [8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group21_pathWords54.checked 22299605617167 = true from checked_of_cells (cells := group21_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, some w107, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w19719,
  some w2840, some w1913, none, none, none, none, none, none, some w5, some w1112, some w126, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, none, none, some w837,
  some w418, some w41, none, none, some w17, some w359, some w15, none, none, some w246, none, none,
  none, none, none, none, none, none, none, some w5561, some w16, some w445, none, none,
  none, none, some w73, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, some w2448, some w583, some w189, none, none, none, none, none, none,
  some w321, some w18769, some w4175, some w1487, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3259, none, some w2660, some w2068, none, none, none,
  none, none, none, none, none, some w11124, some w10032, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4756
]
private def group21_pathWords55 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591215535205, 654885069925, 728117617765, 0, 0, 0, 0,
  0, 0, 517982987350, 591215535190, 654885069910, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 0, 0, 36951184417,
  41397146657, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 0,
  36947060034, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 36951179795, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36950970949, 40930316869, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936710, 36950970950, 40930316870, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1738740293, 0, 2275611205, 2557678149, 0, 0, 0,
  0, 0, 0, 0, 0, 2275611206, 2557678150, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586986104
]⟩

private def group21_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605623319, group21_pathWords55, 3, [4, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group21_pathWords55.checked 22299605623319 = true from checked_of_cells (cells := group21_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w6544, none, some w147, none, some w11, none, none,
  some w26, some w2, some w285, some w5886, none, some w1028, none, some w50, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w27, some w782,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, some w978, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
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
  none, none, none, none, none, none, none, none, none, some w4528, none, some w996,
  some w3806, some w149, none, none, none, none, none, none, none, some w3129, some w7778, some w312,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w9106, some w23841, none, none, none, none,
  none, none, none, none, none, some w11095
]
private def group21_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 435815068225, 0, 591218950705, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 435815067970, 0, 591218950450,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 654885131350, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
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
  0, 0, 0, 609647153, 0, 1164419873, 1468637985, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 1164419858, 1468637970, 1737073426,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450848788, 1702507028, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1738744133
]⟩

private def group21_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299606008351, group21_pathWords56, 2, [0, 1, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group21_pathWords56.checked 22299606008351 = true from checked_of_cells (cells := group21_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w147, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w155,
  none, some w630, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w281, some w1707,
  some w4810, some w141, none, none, some w17, some w273, some w15, some w303, none, some w1706, none, some w142,
  none, none, none, none, none, none, none, some w3846, some w16, some w333, none, none,
  none, none, some w432, some w22, none, some w9329, some w162, some w1626, none, none, none, none,
  none, some w87, some w21, none, some w583, none, none, none, none, none, none, none,
  some w96, some w471, some w1068, none, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, some w149, none, some w12590, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6391, none, some w1476, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2526
]
private def group21_pathWords57 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 591218950705, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591218946340, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 32373953569, 36951184161,
  40930333729, 45507564321, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  36951184146, 0, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 36951114259, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 36951109924, 40926261540, 45507490084, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 1737073441, 0,
  2309444385, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1702506788, 0, 2271555876, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275615830
]⟩

private def group21_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299606008599, group21_pathWords57, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group21_pathWords57.checked 22299606008599 = true from checked_of_cells (cells := group21_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w2352, some w1, some w1798, some w137, some w2033, none, some w147, none, some w11, none, none,
  none, some w1797, some w136, some w2032, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w2913,
  some w2840, none, none, none, none, none, none, none, some w5, some w185, some w126, none,
  none, none, none, none, none, none, none, some w2457, none, none, none, none,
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
  none, none, none, none, none, none, none, none, none, some w23328, none, some w23574,
  some w5767, some w23812, none, none, none, none, none, none, none, some w23573, some w9101, some w23811,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3258, some w6391, none, none, none, none,
  none, none, none, none, none, some w3259
]
private def group21_pathWords58 : PathTable 10 := ⟨#[
  0, 156321225265, 251665994785, 302116348705, 362514326305, 430965367585, 0, 591218950705, 0,
  728121033265, 0, 0, 0, 302116348690, 362514326290, 430965367570, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146403445, 654885069925, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403415, 0, 0, 0, 0,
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
  0, 0, 0, 610630193, 0, 1180148513, 1416078113, 1683464993, 0,
  0, 0, 0, 0, 0, 0, 1180148498, 1416078098, 1683464978,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450848548, 1702506788, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1738740293
]⟩

private def group21_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299606016535, group21_pathWords58, 2, [0, 1, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group21_pathWords58.checked 22299606016535 = true from checked_of_cells (cells := group21_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, some w143, some w147, some w2403, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w664,
  none, some w30756, none, some w28, none, some w0, none, none, none, none, some w7, some w344,
  some w3707, some w10440, some w2920, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w25925, some w4768, some w14, some w5250, some w1690, some w837,
  some w79, some w41, none, none, some w436, some w51, some w15, none, some w1413, some w7932, some w10277, some w1132,
  none, none, none, some w4769, some w3269, none, some w27482, some w9330, some w16, some w1251, none, none,
  none, none, some w73, some w22, some w895, some w10252, some w1225, some w1131, none, none, none, none,
  none, some w400, some w21, none, some w583, none, none, none, none, none, none, none,
  some w479, some w471, some w6941, some w6172, none, none, none, none, none, none, none, some w662,
  some w35, some w2605, none, none, none, none, none, none, none, none, some w28922, some w37,
  none, none, none, none, none, none, none, none, none, some w29598, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, none, none, none, none, some w6423, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w12689
]
private def group21_pathWords59 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 508218087985, 591218950705, 653444676145,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 298091905555, 0, 445225518355, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  508168935460, 591218938660, 662252714020, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 13566113361, 18630744097, 23211909921, 27181742641, 32373941329, 36951184417,
  40926265905, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 0, 32373937474,
  36951183666, 40930317634, 45507563826, 0, 0, 0, 18630744099, 23213998611, 0,
  32908657939, 36951183651, 40926265875, 45507563811, 0, 0, 0, 0, 23211909924,
  27793174820, 32373940564, 36951183652, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 0, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36409779286, 40930320726, 43777271926, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41390589287, 45502109031, 0,
  0, 0, 0, 0, 0, 0, 0, 41463124776, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44934705801, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 0, 0,
  0, 0, 2808431153, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2808419108
]⟩

private def group21_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299609678423, group21_pathWords59, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group21_pathWords59.checked 22299609678423 = true from checked_of_cells (cells := group21_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w143, some w147, some w2403, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w664,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w109,
  none, none, some w62, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w4768, some w14, some w5250, some w2598, some w837,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, none, none, none,
  none, none, none, some w4769, some w3269, none, some w248, some w2297, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w7361, some w4809, some w326, none, none, none, none,
  none, some w146, some w21, none, some w583, none, none, none, none, none, none, none,
  some w159, some w471, some w2125, none, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, none, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2433
]
private def group21_pathWords60 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508218087985, 591218950705, 653444676145,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298091905555, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630744097, 23211909921, 27181742641, 31761930801, 36951184417,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18630744099, 23213998611, 0,
  31763630499, 36951183891, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 34917217876, 40930316884, 43774408276, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36409779286, 40930316886, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 0, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2558144804
]⟩

private def group21_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299609678487, group21_pathWords60, 3, [0, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group21_pathWords60.checked 22299609678487 = true from checked_of_cells (cells := group21_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w143, some w147, some w2403, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w664,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w15565,
  none, some w630, some w62, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w25864, some w25969, some w4768, some w14, some w5250, some w281, some w1707,
  some w4810, some w141, none, none, some w17, some w51, some w15, some w373, none, some w1706, none, some w142,
  none, none, none, some w4769, some w3269, some w26939, some w248, some w1159, some w16, some w92, none, none,
  none, none, some w73, some w22, some w2077, some w3847, some w162, some w365, none, none, none, none,
  none, some w26937, some w21, none, some w583, none, none, none, none, none, none, none,
  some w27480, some w471, some w28930, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1389, none, none, none, none, none, none, none, none, some w28923, some w37,
  none, none, none, none, none, none, none, none, none, some w29600, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, none, none, none, none, some w3963, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w5227
]
private def group21_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 508218087985, 591218950705, 653444676145,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298091905555, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 445225505620,
  0, 591218946340, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10899383601, 14335776801, 18630744097, 23211909921, 27181742641, 32373953569, 36951184161,
  40930333729, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 0,
  36951184146, 0, 45507564306, 0, 0, 0, 18630744099, 23213998611, 27826594899,
  31763630499, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 31763109924, 36951184164, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27826594101, 32373936709, 0, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32908645206, 36409779286, 41465025366, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 41463132456, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44934828681, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 0, 0,
  0, 0, 2740353057, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2808426788
]⟩

private def group21_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299609678615, group21_pathWords61, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group21_pathWords61.checked 22299609678615 = true from checked_of_cells (cells := group21_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, none, some w143, some w147, some w2403, some w11, none, none,
  none, some w2, none, none, some w1117, none, some w11740, none, none, none, none, some w664,
  some w30305, none, some w31206, some w28, some w32285, some w0, none, none, none, none, some w7, none,
  some w401, none, some w6213, none, none, none, none, none, none, some w4, some w4405, some w11727,
  some w3723, some w1177, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, some w3569, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w3269, none, some w248, none, some w16, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w21, none, some w583, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w35, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w12481, none, some w17444, none,
  some w24651, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1139, none, some w4317, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group21_pathWords62 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 0, 508218087985, 591218950705, 653444676145,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  654885086530, 0, 0, 0, 0, 298091905555, 361458464275, 0, 526538528275,
  591218950675, 663440610835, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 0, 654885131860, 0, 0, 0, 0, 0, 0,
  444690797125, 507136016965, 591218684485, 662253830725, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662253683335, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 23213998611, 0,
  31763630499, 0, 40926265875, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373936709, 0, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1411937811,
  0, 2015647251, 0, 2552518163, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333, 0, 2557874757, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group21_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299609679383, group21_pathWords62, 2, [2, 4, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group21_pathWords62.checked 22299609679383 = true from checked_of_cells (cells := group21_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group21_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w143, some w147, some w2403, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, some w664,
  some w19383, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, none, none, none, none, none, none, some w4, some w211, none,
  some w1101, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w5250, some w3978, some w837,
  some w79, some w41, none, none, some w17, some w359, some w15, none, none, none, none, none,
  none, none, none, some w14937, some w3269, none, some w248, some w5561, some w16, some w445, none, none,
  none, none, some w73, some w22, none, some w7361, some w584, some w326, none, none, none, none,
  none, some w87, some w21, some w18545, some w583, some w2126, none, none, none, none, none, none,
  some w321, some w471, some w4175, none, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17588, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w7811
]
private def group21_pathWords63 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 508218087985, 591218950705, 653444676145,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 298091905555, 362516414995, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 662249698885, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27181742641, 31745153585, 36951184417,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18919031315, 23213998611, 0,
  31763630499, 36951179795, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 34917217876, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 34917217861, 40930316869, 43774408261, 0, 0, 0,
  0, 0, 0, 32373936710, 36409779286, 40930316870, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2309448737, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2591446056
]⟩

private def group21_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299609686551, group21_pathWords63, 3, [0, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group21_pathWords63.checked 22299609686551 = true from checked_of_cells (cells := group21_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch36 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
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
  none, some w9, some w1, some w3, none, some w1370, some w143, some w147, some w2403, some w11, none, none,
  none, some w2, none, none, none, some w745, none, none, none, none, none, some w664,
  none, some w30555, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, some w311, some w62, some w2134, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w8707, some w126, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w1987, none, none, none, none, none,
  none, none, none, none, none, some w2053, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4768, some w14, some w5250, none, some w837,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, none, some w1694, none,
  none, none, none, some w4769, some w3269, none, some w248, some w1159, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w1820, some w928, some w3549, none, none, none, none,
  none, some w87, some w21, some w15247, some w583, some w1241, none, none, none, none, none, none,
  some w96, some w471, some w1200, some w1390, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w3413,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w751, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2658, some w612, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w7811
]
private def group22_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434902833265, 508218087985, 591218950705, 653444676145,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 0, 0, 0, 0, 298091905555, 0, 434908014355, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 662249698900, 728033752660, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591213569110, 654885069910, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662254801960, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700472181385,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630744097, 23211909921, 27181742641, 0, 36951184417,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 41390925122, 0, 0, 0, 0, 18630744099, 23213998611, 0,
  31763630499, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946671188, 41391584852, 45502002772, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36950848069, 40930316869, 45507228229, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40920884310, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43779511336,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2271560241, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2266178646, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2591446056
]⟩

private def group22_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299609711127, group22_pathWords0, 3, [0, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group22_pathWords0.checked 22299609711127 = true from checked_of_cells (cells := group22_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w30556, some w143, some w107, some w2403, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w664,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w1191, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w1112, some w126, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4768, some w14, some w5250, none, some w837,
  some w418, some w41, none, none, some w17, some w51, some w15, none, none, some w246, none, none,
  none, none, none, some w4769, some w3269, some w26700, some w248, some w1159, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w7361, some w1921, some w2399, none, none, none, none,
  none, some w87, some w21, some w2448, some w583, some w189, none, none, none, none, none, none,
  some w96, some w471, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w1376, some w37,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w751, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372, some w612, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w7811
]
private def group22_pathWords1 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434908014385, 508218087985, 591152960545, 653444676145,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298091905555, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591215535190, 654885069910, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630744097, 23211909921, 27181742641, 0, 36951184417,
  41397146657, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36947060034, 0, 0, 0, 0, 0, 18630744099, 23213998611, 27181750899,
  31763630499, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 34917217876, 40837019220, 45502133844, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36950970949, 40930316869, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2271560241, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2591446056
]⟩

private def group22_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299609809431, group22_pathWords1, 3, [0, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group22_pathWords1.checked 22299609809431 = true from checked_of_cells (cells := group22_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2156, some w143, some w147, some w2403, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w664,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w155,
  none, none, some w62, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w4339, some w837,
  some w79, some w41, none, none, some w17, some w273, some w15, some w303, none, none, none, none,
  none, none, none, some w26192, some w3269, some w26770, some w248, some w3846, some w16, some w333, none, none,
  none, none, some w432, some w22, none, some w7361, some w584, some w326, none, none, none, none,
  none, some w87, some w21, none, some w583, none, none, none, none, none, none, none,
  some w96, some w471, some w1068, none, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w11138, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2526, some w612, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w7811
]
private def group22_pathWords2 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 443793578545, 508218087985, 591218950705, 653444676145,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298091905555, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 31476718129, 36951184417,
  40926265905, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  0, 0, 0, 0, 0, 0, 18650595859, 23213998611, 27240530451,
  31763630499, 36951114259, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 34917217876, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2309444641, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275615830, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2591446056
]⟩

private def group22_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299610202647, group22_pathWords2, 3, [0, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group22_pathWords2.checked 22299610202647 = true from checked_of_cells (cells := group22_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w2555, some w147, some w1561, some w11, none, none,
  some w30117, some w2, none, none, none, none, some w1396, none, none, none, none, some w19362,
  none, none, some w1528, some w28, some w31828, some w0, none, none, none, none, some w7, none,
  none, none, some w598, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, some w1610, none, none,
  none, none, none, none, none, none, some w32282, none, none, none, none, none,
  none, none, none, none, none, some w32728, none, none, none, none, none, none,
  none, none, none, none, none, some w25773, none, some w139, some w14, some w26693, none, some w837,
  some w79, some w41, none, none, some w17, some w18096, some w15, none, none, some w27519, none, some w2026,
  none, none, none, some w14913, some w26493, some w26690, none, some w1159, some w16, some w92, none, none,
  none, none, some w26494, some w22, none, some w18540, some w2986, some w1009, none, none, none, none,
  none, some w26936, some w21, none, some w583, none, none, none, none, none, none, none,
  some w27478, some w471, some w28928, some w29615, none, none, none, none, none, none, none, some w115,
  some w35, some w2398, none, none, none, none, none, none, none, none, some w28926, some w29605,
  none, none, none, none, none, none, none, none, none, some w29604, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3950, none, none, none, none,
  some w4546, none, none, none, none, none, none, none, none, none, some w2433
]
private def group22_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508217764225, 591218950705, 662268372865,
  728121033265, 0, 0, 212762846530, 298089816850, 0, 0, 0, 0,
  662255920450, 0, 0, 0, 0, 298091905315, 0, 0, 508217624995,
  591218950675, 653141567395, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728017028455, 0, 0,
  0, 0, 0, 0, 0, 0, 663410189080, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 718958375305,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754356097, 0, 18630613553, 23211909921, 27181426561, 0, 36951184417,
  40926265905, 45507564577, 0, 0, 15729124674, 18630744082, 23211909906, 0, 0,
  34689475906, 0, 43780629826, 0, 0, 0, 18630744083, 23213998371, 27181287331,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23213998372,
  27793174820, 0, 34665559636, 41390995028, 43790136916, 0, 0, 0, 0,
  0, 27826590277, 32373936709, 0, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32908584022, 36409779286, 41464964182, 44964193366, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45501007207, 0,
  0, 0, 0, 0, 0, 0, 0, 41463136792, 44934898456,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44934898057, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164411171, 0,
  0, 0, 0, 2557891619, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2558144804
]⟩

private def group22_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299607581207, group22_pathWords3, 3, [2, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group22_pathWords3.checked 22299607581207 = true from checked_of_cells (cells := group22_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w314, none, none, some w31209, none, some w32287, none, none, none,
  some w26, some w313, some w698, none, some w31208, some w1028, some w354, some w50, none, none, none, none,
  some w30268, none, none, some w1135, none, some w56, none, none, none, none, some w6539, none,
  some w885, none, some w886, none, none, none, none, none, none, some w6548, none, some w10439,
  some w3091, some w800, none, none, none, none, none, none, some w6557, none, some w6577, none,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w10455, none, none, none, none, none,
  none, none, none, none, none, some w10471, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w6095, some w2490, none, none, some w11426,
  some w2344, some w29621, none, none, none, some w3143, some w2489, none, none, some w18548, some w124, some w771,
  none, none, none, some w26109, none, none, none, some w1744, some w123, some w93, none, none,
  none, none, some w12832, some w12886, some w12963, some w18770, some w4818, some w1451, none, none, none, none,
  none, some w15050, some w12962, some w27552, some w13157, some w5042, none, none, none, none, none, none,
  some w15144, some w1551, some w15358, some w13209, none, none, none, none, none, none, none, some w268,
  some w657, some w1357, none, none, none, none, none, none, none, none, some w15356, some w19176,
  none, none, none, none, none, none, none, none, none, some w15428, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4545, some w25404, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w12688
]
private def group22_pathWords4 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298091905825, 0, 0, 526539449665, 0, 663441532225,
  0, 0, 0, 251665994770, 298091905810, 361107130210, 0, 526539375970, 591218950450,
  662372242450, 728121033010, 0, 0, 0, 0, 361086036355, 0, 0,
  591218950435, 0, 728121032995, 0, 0, 0, 0, 371423982100, 0,
  526539368020, 0, 663441450580, 0, 0, 0, 0, 0, 0,
  445225574725, 0, 591218749765, 662372229445, 728120832325, 0, 0, 0, 0,
  0, 0, 526539428950, 0, 663441511510, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 663410184760, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 718958306185,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630744113, 23213998881, 0, 0, 36409861441,
  41398265153, 44966241601, 0, 0, 0, 18630744114, 23213998866, 0, 0,
  35340571666, 40926265650, 43896951826, 0, 0, 0, 17488652675, 0, 0,
  0, 36951184403, 40926265635, 45507564563, 0, 0, 0, 0, 23213998868,
  27826598420, 32908715604, 36951171860, 41398264340, 45507552020, 0, 0, 0, 0,
  0, 27826598213, 32908714309, 35340558661, 41465094469, 43896938821, 0, 0, 0,
  0, 0, 0, 32908710998, 36409840726, 41465091158, 44966220886, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40854701415, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41463136568, 44934894136,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44934894473, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557878597, 2810388805, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2808222601
]⟩

private def group22_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299613874703, group22_pathWords4, 3, [4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group22_pathWords4.checked 22299613874703 = true from checked_of_cells (cells := group22_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w4837, none, some w132, some w147, some w4034, some w11, none, none,
  some w26, some w2, some w19424, none, some w131, some w1028, some w4033, some w50, none, none, none, none,
  some w3703, none, none, some w28, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  some w650, none, none, none, none, none, none, none, some w34, none, some w978, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w5251, some w1344, some w5551,
  some w79, some w41, none, none, some w17, some w51, some w15, some w5805, some w708, some w5550, some w124, some w88,
  none, none, none, none, some w26496, some w6116, none, some w1744, some w16, some w93, none, none,
  none, none, some w201, some w82, none, none, none, none, none, none, none, none,
  none, some w239, some w86, some w7900, some w1726, some w1542, none, none, none, none, none, none,
  some w232, some w1551, some w4606, none, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23681, none,
  none, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w12623
]
private def group22_pathWords5 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371423986225, 0, 508224447265, 591218950705, 653999448865,
  728121033265, 0, 0, 251665994770, 298089816850, 371423985970, 0, 508224447250, 591218950450,
  653999448850, 728121033010, 0, 0, 0, 0, 371423986195, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654885131350, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27187979041, 31764027953, 35524158241,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27187979026, 31764027954,
  35524158226, 40926265650, 45507564562, 0, 0, 0, 0, 23213999123, 27826602515,
  0, 36951184403, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 35468322661, 40930320709, 43789879141, 0, 0, 0,
  0, 0, 0, 32373937238, 36409840726, 40930317398, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1418175250, 0,
  0, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2558144837
]⟩

private def group22_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299622261279, group22_pathWords5, 3, [1, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group22_pathWords5.checked 22299622261279 = true from checked_of_cells (cells := group22_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w19426, none, some w132, some w76, some w4034, some w13, none, none,
  none, some w2, some w19425, none, some w131, some w75, some w4033, some w12, none, none, none, none,
  some w3703, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w18368, some w1344, some w5551,
  some w80, some w41, none, none, some w17, some w51, some w15, some w18367, some w708, some w5550, some w85, some w204,
  none, none, none, none, some w11303, some w6116, none, some w1159, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, some w7900, some w583, some w734, none, none, none, none, none, none,
  some w96, some w471, some w1068, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4307, none,
  none, none, some w17726, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4547
]
private def group22_pathWords6 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371423986465, 0, 508224447265, 591218950945, 653999448865,
  728121033505, 0, 0, 0, 298089816850, 371423986450, 0, 508224447250, 591218950930,
  653999448850, 728121033490, 0, 0, 0, 0, 371423986195, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27826602785, 31764027953, 35524158241,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27826602770, 31764027954,
  35524158226, 40926266130, 45507564594, 0, 0, 0, 0, 23213999139, 27826602515,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 35468322661, 40930316869, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450722066, 0,
  0, 0, 2591572754, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2558145093
]⟩

private def group22_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299622261303, group22_pathWords6, 3, [1, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group22_pathWords6.checked 22299622261303 = true from checked_of_cells (cells := group22_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w4837, some w30762, some w132, some w147, some w4034, some w11, none, none,
  none, some w2, none, none, some w131, none, some w4033, none, none, none, none, some w30256,
  some w3703, some w30761, none, some w28, none, some w0, none, none, none, none, some w7, some w109,
  some w3186, none, some w3439, none, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w26287, some w14, some w5251, none, none,
  some w79, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w73, some w22, none, none, some w4809, none, none, none, none, none,
  none, some w146, none, none, some w583, none, none, none, none, none, none, none,
  none, none, some w2125, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  some w11066, some w149, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3258, some w472, none, none, some w2433, none,
  none, none, none, none, none, some w1787, none, none, some w14700, none, none, none,
  none, none, none, none, none, none, some w11158
]
private def group22_pathWords7 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371423986225, 445225652785, 508224447265, 591218950705, 653999448865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  653999448850, 0, 0, 0, 0, 311829090835, 371423986195, 445225652755, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  508183161220, 0, 662249498500, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 19489318177, 23211909921, 27187979041, 0, 0,
  40926265905, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 40930316884, 0, 0, 0, 0, 0,
  0, 27793174821, 0, 0, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 40930316886, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 1418175265, 1737073441, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450848548, 1737073444, 0, 0, 2558144804, 0, 0, 0, 0,
  0, 0, 1737073445, 0, 0, 2558144805, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2558145110
]⟩

private def group22_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299622261399, group22_pathWords7, 2, [0, 3, 4, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group22_pathWords7.checked 22299622261399 = true from checked_of_cells (cells := group22_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w30080, some w1, some w30258, some w4837, some w30764, some w132, some w147, some w4034, some w11, none, none,
  none, some w30257, none, some w30763, some w131, none, some w4033, none, none, none, none, none,
  some w3703, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, some w630, none, some w67, none, none, none, none, none, some w30760, none, none,
  some w196, none, none, none, none, none, none, none, some w31210, none, some w32288, none,
  none, none, none, none, none, none, none, some w6, none, some w1833, none, none,
  none, none, none, none, none, none, some w32280, none, none, none, none, none,
  none, none, none, none, none, some w32726, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w26288, some w14, some w5251, some w27492, some w1707,
  some w28940, some w141, none, none, some w17, some w26289, some w15, some w5805, some w27491, some w1706, some w28939, some w142,
  none, none, none, none, some w11303, some w6116, none, some w1159, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w3847, some w162, some w365, none, none, none, none,
  none, some w26942, some w27488, some w7900, some w28936, some w734, none, none, none, none, none, none,
  some w27490, some w471, some w28938, some w29622, none, none, none, none, none, none, none, some w115,
  some w2984, some w4626, none, none, none, none, none, none, none, none, some w28924, some w29599,
  none, none, none, none, none, none, none, none, none, some w29601, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w17373, none, none, some w24928, none, none, none,
  none, none, none, none, none, none, some w14687
]
private def group22_pathWords8 : PathTable 10 := ⟨#[
  0, 156928271665, 251665994785, 311829091105, 371423986225, 445225653025, 508224447265, 591218950705, 653999448865,
  728121033265, 0, 0, 0, 311829091090, 0, 445225653010, 508224447250, 0,
  653999448850, 0, 0, 0, 0, 0, 371423986195, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591218946340, 0, 728121028900, 0, 0, 0, 0, 0,
  445225640245, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 526540477270, 0, 663442559830, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728066241895, 0, 0,
  0, 0, 0, 0, 0, 0, 663410119240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 718957257865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 19489318193, 23211909921, 27187979041, 32908792609, 36951184161,
  41465172769, 45507564321, 0, 0, 15729124674, 19489318194, 23211909906, 27187979026, 32908792594,
  36951184146, 41465172754, 45507564306, 0, 0, 0, 0, 23213999139, 27826602515,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36951184164, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27826602549, 32908779829, 35468322661, 41465159989, 43774150501, 0, 0, 0,
  0, 0, 0, 32908780374, 36409779286, 41465160534, 44967269206, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40871474535, 45504148839, 0,
  0, 0, 0, 0, 0, 0, 0, 41463132744, 44934828616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44934833289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736712501, 0, 0, 2591572533, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2554467158
]⟩

private def group22_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299622261527, group22_pathWords8, 3, [4, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group22_pathWords8.checked 22299622261527 = true from checked_of_cells (cells := group22_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w4837, none, some w132, some w147, some w4034, some w11, none, none,
  none, some w2, none, none, some w131, none, some w4033, none, none, none, none, none,
  some w3703, none, some w31212, some w28, some w32290, some w0, none, none, none, none, some w7, none,
  some w72, none, some w746, none, none, none, none, none, none, some w4, some w2455, none,
  some w2226, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, some w2464, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w26068, none, none, none, some w27493, none,
  some w28941, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w27494, none, some w16, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w35, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2654, none,
  none, none, some w24197, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17486, none,
  some w11171, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group22_pathWords9 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371423986225, 0, 508224447265, 591218950705, 653999448865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  653999448850, 0, 0, 0, 0, 0, 371423986195, 0, 526540694035,
  591218950675, 663442776595, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 654885070420, 0, 0, 0, 0, 0, 0,
  444690797125, 507363629125, 0, 662249568325, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249559175, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15695369761, 0, 0, 0, 32908793377, 0,
  41465173537, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  32908793379, 0, 40926265875, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 980833313, 0, 0, 0, 2056798769,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2056798739, 0, 2591572499, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group22_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299622263319, group22_pathWords9, 2, [0, 2, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group22_pathWords9.checked 22299622263319 = true from checked_of_cells (cells := group22_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w30359, none, some w31214, some w147, some w32292, some w11, none, none,
  none, some w2, some w30358, none, some w31213, none, some w32291, none, none, none, none, none,
  some w3703, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w31211, some w118,
  some w32289, some w18, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w25809, some w25988, some w26286, some w14, some w5251, some w4150, some w5551,
  some w4615, some w29624, none, none, some w17, some w26285, some w15, some w5805, some w27495, some w5550, some w28942, some w29623,
  none, none, none, none, some w11303, some w6116, none, some w1159, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w2544, none, some w165, none, none, none, none,
  none, some w87, some w21, some w8562, some w160, some w475, none, none, none, none, none, none,
  some w27489, some w471, some w28937, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1796, none, none, none, none, none, none, none, none, some w28919, some w37,
  none, none, none, none, none, none, none, none, none, some w29595, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4121, some w17853, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25387
]
private def group22_pathWords10 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 363086701345, 0, 526540694305, 591218950705, 663442776865,
  728121033265, 0, 0, 0, 298089816850, 363086701330, 0, 526540694290, 0,
  663442776850, 0, 0, 0, 0, 0, 371423986195, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 526540477285, 591218807365, 663442559845, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9808016945, 14624064545, 19489317665, 23211909921, 27187979041, 31736824865, 35524158241,
  41396175905, 44967486241, 0, 0, 15729124674, 19489317650, 23211909906, 27187979026, 32908793394,
  35524158226, 41465173554, 44967486226, 0, 0, 0, 0, 23213999139, 27826602515,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36951175460, 0, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36951175749, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32908779830, 36409779286, 41465159990, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45504140135, 0,
  0, 0, 0, 0, 0, 0, 0, 41462993480, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44932605065, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557882949, 2808287813, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2808292489
]⟩

private def group22_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299622265367, group22_pathWords10, 3, [4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group22_pathWords10.checked 22299622265367 = true from checked_of_cells (cells := group22_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w132, some w147, some w4034, some w11, none, none,
  none, some w2, some w136, none, some w131, none, some w4033, none, none, none, none, none,
  some w3703, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, none,
  some w2840, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w26456, some w5251, some w2670, some w5551,
  some w28505, some w41, none, none, some w17, some w359, some w26455, some w5805, some w2669, some w5550, some w28504, none,
  none, none, none, none, some w11303, some w6116, none, some w5561, some w16, some w445, none, none,
  none, none, some w73, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, some w11424, some w583, some w734, none, none, none, none, none, none,
  some w321, some w471, some w4175, none, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24220, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4756
]
private def group22_pathWords11 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 508224447265, 591218950705, 653999448865,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 508224447250, 0,
  653999448850, 0, 0, 0, 0, 0, 371423986195, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 654885069925, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23161447201, 27187979041, 31751512865, 35524158241,
  40876090145, 45507564577, 0, 0, 15729124674, 18916942610, 23161447186, 27187979026, 31751512850,
  35524158226, 40876090130, 0, 0, 0, 0, 0, 23213999139, 27826602515,
  0, 36951179795, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36409779301, 40930316869, 43774150501, 0, 0, 0,
  0, 0, 0, 32373936710, 36409779286, 40930316870, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2221384481, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586986104
]⟩

private def group22_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299622269463, group22_pathWords11, 3, [0, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group22_pathWords11.checked 22299622269463 = true from checked_of_cells (cells := group22_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w1489, some w1, some w3, some w4837, some w30579, some w132, some w147, some w4034, some w11, none, none,
  none, some w2, none, none, some w131, none, some w4033, none, none, none, none, none,
  some w3703, some w30578, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, none, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w1494, none, none, none, none, none,
  none, none, none, none, none, some w1562, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w5251, some w1344, some w5551,
  some w79, some w41, none, none, some w17, some w51, some w15, some w5805, some w708, some w5550, some w11476, none,
  none, none, none, none, some w26410, some w6116, none, some w1159, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w407, some w343, none, none, none, none, none,
  none, some w87, some w21, some w284, some w583, some w734, none, none, none, none, none, none,
  some w96, some w471, some w1068, some w3547, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w2395, some w1794,
  none, none, none, none, none, none, none, none, none, some w2027, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3259, none, none, some w4547, none, none, none,
  none, none, none, none, none, none, some w612
]
private def group22_pathWords12 : PathTable 10 := ⟨#[
  0, 169202981425, 251665994785, 298089816865, 371423986225, 435009778225, 508224447265, 591218950705, 653999448865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  653999448850, 0, 0, 0, 0, 0, 371423986195, 435009778195, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249629000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700389414025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27187979041, 31764027953, 35524158241,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27187979026, 31764027954,
  35524158226, 40874965554, 0, 0, 0, 0, 0, 22692917779, 27826602515,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 40930316869, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 43774346326, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391973704, 43774338376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43796288649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1738740293, 0, 0, 2558145093, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830
]⟩

private def group22_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299622326807, group22_pathWords12, 3, [4, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group22_pathWords12.checked 22299622326807 = true from checked_of_cells (cells := group22_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w2306, some w30581, some w132, some w107, some w4034, some w1516, none, none,
  none, some w2, none, some w30580, some w131, none, some w4033, some w1515, none, none, none, none,
  some w3703, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  some w196, some w1937, none, none, none, none, none, none, some w5, some w1112, some w126, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w26411, some w5251, none, none,
  some w2023, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w87, none, none, some w583, some w189, none, none, none, none, none, none,
  none, none, some w181, some w523, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w11066, some w4966, none, none, some w193, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3259, none, none, some w2068, some w1539, none, none,
  none, none, none, none, none, none, some w612, some w6875, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25379
]
private def group22_pathWords13 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371307676705, 435009778465, 508224447265, 591152960545, 653999448865,
  728069731105, 0, 0, 0, 298089816850, 0, 435009778450, 508224447250, 0,
  653999448850, 728069731090, 0, 0, 0, 0, 371423986195, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 728066242405, 0, 0, 0, 0,
  0, 0, 517982987350, 591215535190, 654885069910, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 22692918049, 27187979041, 0, 0,
  40874963745, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 0, 0, 40930316869, 45507351109, 0, 0, 0,
  0, 0, 0, 0, 0, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1418175265, 1699246881, 0,
  0, 2557891617, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1738740293, 0, 0, 2557678149, 2844209733, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830, 2805015638, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2805015689
]⟩

private def group22_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299622392343, group22_pathWords13, 2, [0, 4, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group22_pathWords13.checked 22299622392343 = true from checked_of_cells (cells := group22_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1301, some w84, some w132, some w147, some w4034, some w11, none, none,
  none, some w2, some w1300, some w83, some w131, none, some w4033, none, none, none, none, none,
  some w3703, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  some w196, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w202, some w5251, some w1344, some w5551,
  some w79, some w41, none, none, some w17, some w51, some w203, some w5805, some w708, some w5550, some w11476, none,
  none, none, none, none, some w11303, some w6116, none, some w1159, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, some w1066, some w583, some w734, none, none, none, none, none, none,
  some w96, some w471, some w1068, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w11066, none, none, none, some w24680, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4547
]
private def group22_pathWords14 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371322364705, 434991899425, 508224447265, 591218950705, 653999448865,
  728121033265, 0, 0, 0, 298089816850, 371322364690, 434991899410, 508224447250, 0,
  653999448850, 0, 0, 0, 0, 0, 371423986195, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 22675039009, 27187979041, 31764027953, 35524158241,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27187979026, 31764027954,
  35524158226, 40874965554, 0, 0, 0, 0, 0, 23213999139, 27826602515,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 40930316869, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1418175265, 0, 0,
  0, 2554831649, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2558145093
]⟩

private def group22_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299622523415, group22_pathWords14, 3, [0, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group22_pathWords14.checked 22299622523415 = true from checked_of_cells (cells := group22_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w4837, some w1591, some w132, some w147, some w4034, some w11, none, none,
  none, some w2, none, some w1590, some w131, none, some w4033, none, none, none, none, none,
  some w3703, some w30611, none, some w28, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, some w185, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w5251, some w2750, some w5551,
  some w28501, some w41, none, none, some w17, some w273, some w15, some w5805, some w3158, some w5550, some w28500, none,
  none, none, none, none, some w26539, some w6116, none, some w3846, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, some w7900, some w583, some w734, none, none, none, none, none, none,
  some w96, some w471, some w1068, some w5857, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2526, some w612, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w5499
]
private def group22_pathWords15 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371423986225, 443799937825, 508224447265, 591218950705, 653999448865,
  728121033265, 0, 0, 0, 298089816850, 0, 443799937810, 508224447250, 0,
  653999448850, 0, 0, 0, 0, 0, 371423986195, 435848495635, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27187979041, 31483077409, 35524158241,
  40875041569, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27187979026, 31483077394,
  35524158226, 40875041554, 0, 0, 0, 0, 0, 23531635219, 27826602515,
  0, 36951114259, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 35468322661, 40930316869, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 43774150486, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275615830, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586985848
]⟩

private def group22_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299622785559, group22_pathWords15, 3, [5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group22_pathWords15.checked 22299622785559 = true from checked_of_cells (cells := group22_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w4837, none, some w132, some w147, some w4034, some w11, none, none,
  none, some w2, none, none, some w131, none, some w4033, none, none, none, none, some w664,
  some w3703, none, none, some w28, some w32283, some w0, none, none, none, none, some w7, none,
  none, none, some w62, none, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, some w1163, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w26066, some w4768, some w14, none, none, none,
  some w28927, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4769, some w3269, none, none, none, some w16, none, none, none,
  none, none, some w73, none, none, none, some w584, none, none, none, none, none,
  none, none, none, none, some w583, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2654, some w996,
  some w11066, none, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w5764, some w9982, none, none, none,
  some w11171, none, none, none, none, none, some w3258, none, none, none, some w2433, none,
  none, none, none, none, none, none, none, none, some w4547
]
private def group22_pathWords16 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371423986225, 0, 508224447265, 591218950705, 653999448865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  653999448850, 0, 0, 0, 0, 298091905555, 371423986195, 0, 0,
  591218950675, 663410213395, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249686375, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15693334561, 18630744097, 23211909921, 0, 0, 0,
  41463138337, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 18630744099, 23213998611, 0,
  0, 0, 40926265875, 0, 0, 0, 0, 0, 23211909924,
  0, 0, 0, 41392043604, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 980833313, 1164419873, 1418175265, 0, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164411411, 1450721811,
  0, 0, 0, 2591572499, 0, 0, 0, 0, 0,
  1450848548, 0, 0, 0, 2558144804, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2558145093
]⟩

private def group22_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299626455575, group22_pathWords16, 2, [0, 2, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group22_pathWords16.checked 22299626455575 = true from checked_of_cells (cells := group22_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w1453, some w2907, some w147, some w19751, some w11, none, none,
  some w26, some w2, some w285, some w11681, some w2834, some w1028, some w19750, some w50, none, none, none, none,
  none, some w218, none, some w28, none, some w0, none, none, none, none, some w27, none,
  some w699, none, some w11734, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w978, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w7879, some w275, some w837,
  some w4001, some w41, none, none, some w17, some w51, some w15, some w11340, some w289, some w1903, some w4174, some w88,
  none, none, none, none, none, some w15052, some w3281, some w1744, some w16, some w93, none, none,
  none, none, some w201, some w11327, some w2148, some w11399, some w18868, none, none, none, none, none,
  none, some w239, some w86, none, some w1726, none, none, none, none, none, none, none,
  some w232, some w1551, some w4606, some w2081, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w398, some w12691, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1992
]
private def group22_pathWords17 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 445225714225, 508292641345, 591218950705, 654285877825,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 445225713970, 508292641090, 591218950450,
  654285877570, 728121033010, 0, 0, 0, 0, 0, 445225714195, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 654285877780, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654885131350, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27826607137, 31768290081, 36951184417,
  40892867361, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27826607122, 31768290066,
  36951184402, 40892867346, 45507564562, 0, 0, 0, 0, 0, 27826607123,
  32908853779, 36951184403, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27254206996, 31768290068, 35810587156, 40892867348, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 40930320709, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36409840726, 40930317398, 43789867126, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2557891602, 2808430898, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866697
]⟩

private def group22_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299639038495, group22_pathWords17, 3, [1, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group22_pathWords17.checked 22299639038495 = true from checked_of_cells (cells := group22_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, none, none, none, none,
  some w26, some w2, none, some w11681, none, some w1028, none, some w50, none, none, none, some w476,
  none, some w15566, none, some w1135, none, some w56, none, none, none, none, some w27, some w19511,
  some w699, some w6567, some w11734, some w580, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w978, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w18369, some w275, some w7933,
  some w4001, some w1037, none, none, none, some w51, some w15, some w11340, some w289, some w1903, some w4174, some w88,
  none, none, none, none, none, some w8498, some w18539, some w2297, some w123, some w176, none, none,
  none, none, some w201, some w11327, some w18538, some w11399, some w1116, some w920, none, none, none, none,
  none, some w146, some w86, none, some w1726, none, none, none, none, none, none, none,
  some w159, some w1551, some w2125, some w2081, none, none, none, none, none, none, none, some w200,
  some w113, none, none, none, none, none, none, none, none, none, some w234, some w114,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9113, none, none, some w8434, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w11158
]
private def group22_pathWords18 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 445225713970, 0, 591218950450,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 445225713955, 0,
  591218950435, 0, 728121032995, 0, 0, 0, 0, 371390558740, 445225706260,
  508292641300, 591218942740, 654285877780, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654885131350, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27826606641, 31768290081, 36951183921,
  40892867361, 45507564081, 0, 0, 0, 18630613554, 23211909906, 27826607122, 31768290066,
  36951184402, 40892867346, 45507564562, 0, 0, 0, 0, 0, 27826606611,
  32908853539, 36951183891, 40926265635, 45507564051, 0, 0, 0, 0, 23211909908,
  27254206996, 32908845844, 35810587156, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 40930320709, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36409840726, 40930316886, 43789867126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1736778516, 0, 0, 2558145044, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2558145110
]⟩

private def group22_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299639038607, group22_pathWords18, 3, [3, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group22_pathWords18.checked 22299639038607 = true from checked_of_cells (cells := group22_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2002, none, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w218, none, some w28, none, some w0, none, none, none, none, some w7, some w19476,
  some w112, none, some w1016, some w1220, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w1112, some w126, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w17974, some w18052, some w14926, some w14, some w15018, some w275, some w837,
  some w4001, some w2153, none, none, some w17, some w14925, some w15, some w15017, some w289, some w246, some w4174, some w2173,
  none, none, none, none, none, some w8499, some w3281, some w1159, some w16, some w92, none, none,
  none, none, some w18228, some w4148, some w956, some w3534, some w2679, some w3690, none, none, none, none,
  none, some w87, some w21, some w2448, some w583, some w189, none, none, none, none, none, none,
  some w96, some w471, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, some w2606, none, none, none, none, none, none, none, none, some w19015, some w37,
  none, none, none, none, none, none, none, none, none, some w19173, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w8394, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6875
]
private def group22_pathWords19 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 443364693025, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 445225714195, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 436101132580,
  508292641060, 0, 654285877540, 728087605540, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591215535190, 654885069910, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9756583729, 14941705249, 18666386209, 23211909921, 27256320801, 31768290081, 36951184417,
  40892867361, 45505475361, 0, 0, 15729124674, 18666386194, 23211909906, 27256320786, 31768290066,
  36947060034, 40892867346, 45505475346, 0, 0, 0, 0, 0, 27826607139,
  32908853779, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23784272164,
  27254206756, 31768290084, 35810586916, 40892838180, 45505475364, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36950970949, 40930316869, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45505323319, 0,
  0, 0, 0, 0, 0, 0, 0, 41459721304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44880250249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1703387937, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2805015638
]⟩

private def group22_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299639169559, group22_pathWords19, 3, [0, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group22_pathWords19.checked 22299639169559 = true from checked_of_cells (cells := group22_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1453, none, some w147, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w218, none, some w28, none, some w0, none, none, none, none, some w7, some w1378,
  some w112, none, some w1016, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w1971, some w275, some w837,
  some w4001, some w41, none, none, some w17, some w273, some w15, some w2168, some w289, none, some w4174, none,
  none, none, none, none, none, some w8499, some w3281, some w3846, some w16, some w333, none, none,
  none, none, some w432, some w4148, some w2538, some w3534, some w28523, none, none, none, none, none,
  none, some w87, some w21, none, some w583, none, none, none, none, none, none, none,
  some w96, some w471, some w1068, some w1069, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2654, none,
  none, some w8394, none, some w12561, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7781, none, some w1223,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2526
]
private def group22_pathWords20 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 445225714225, 0, 591218950705, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 445225714195, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 443868131620,
  508292641060, 0, 654285877540, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27741758241, 31768290081, 36951184417,
  40892867361, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27741758226, 31768290066,
  0, 40892867346, 0, 0, 0, 0, 0, 0, 27826607139,
  32908853779, 36951114259, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27254206756, 31551271204, 35810586916, 40894083364, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 980833313, 0, 0, 1703387937, 0,
  2238161697, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1736786451, 0, 2271560211, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275615830
]⟩

private def group22_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299639562775, group22_pathWords20, 3, [0, 2, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group22_pathWords20.checked 22299639562775 = true from checked_of_cells (cells := group22_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w4837, some w1453, some w132, some w147, some w4034, some w11, none, none,
  none, some w2, none, none, some w131, none, some w4033, none, none, none, none, none,
  some w3703, some w218, none, some w28, some w32284, some w0, none, none, none, none, some w7, none,
  some w112, none, some w1016, none, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, some w2617, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w26067, none, none, none, none, none,
  some w4001, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w16, some w29608, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2654, none,
  none, none, none, none, some w193, some w25399, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w11171, some w4759, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group22_pathWords21 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371423986225, 445225714225, 508224447265, 591218950705, 653999448865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  653999448850, 0, 0, 0, 0, 0, 371423986195, 445225714195, 0,
  591218950675, 663410459155, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 654285877540, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249440615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15693349921, 0, 0, 0, 0, 0,
  40892867361, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 44935168531, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 980833313, 0, 0, 0, 0,
  0, 2557891617, 2808448033, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2591572499, 2808431123, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group22_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299655815703, group22_pathWords21, 2, [0, 2, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group22_pathWords21.checked 22299655815703 = true from checked_of_cells (cells := group22_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, none, some w31216, some w1028, some w32294, some w50, none, none, none, none,
  none, none, some w31215, some w1135, some w32293, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w944, none,
  some w31882, none, none, none, none, none, none, none, some w34, none, some w978, none,
  none, none, none, none, none, none, none, some w39, some w1102, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w26069, none, none, none, some w27500, some w1903, some w28947, none,
  none, none, none, none, none, none, some w27501, some w1744, some w28948, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w1576, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w5763, none, none, none,
  some w2427, some w894, some w24702, none, none, none, none, none, none, none, some w12547, some w1295,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24238, some w2871, none, none, none, none, none, none, none,
  none, none, some w12626
]
private def group22_pathWords22 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 526542782770, 591218950450,
  663444865330, 728121033010, 0, 0, 0, 0, 0, 0, 526542782755,
  591218950435, 663444865315, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 654573773125, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654885131350, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15695500306, 0, 0, 0, 32908923922,
  36951184402, 41465304082, 0, 0, 0, 0, 0, 0, 0,
  32908923923, 36951184403, 41465304083, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 980833298, 0, 0, 0,
  1988731666, 2271559986, 2556928786, 0, 0, 0, 0, 0, 0,
  0, 2019901731, 2271559971, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2253656999, 2586920295, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586920296
]⟩

private def group22_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299672592911, group22_pathWords22, 2, [1, 2, 6, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group22_pathWords22.checked 22299672592911 = true from checked_of_cells (cells := group22_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w19664, none, some w464, none, none,
  some w26, some w2, none, some w19455, none, some w1028, none, some w50, none, none, none, none,
  none, some w19454, none, some w1135, none, some w56, none, none, none, none, some w27, none,
  none, some w1857, none, some w135, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w19660, some w978, some w19910,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, none, none, none,
  some w18802, none, none, none, some w950, some w51, some w15, none, some w1312, some w1903, some w124, some w88,
  none, none, none, some w134, some w18169, none, some w1166, some w1744, some w123, some w93, none, none,
  none, none, some w787, some w82, none, some w5271, some w4362, some w474, none, none, none, none,
  none, some w992, some w86, some w18648, some w1726, some w19185, none, none, none, none, none, none,
  some w1022, some w1551, some w4606, some w19184, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w19177, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6405, none, some w1738, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group22_pathWords23 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 589008692545, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 434886047890, 0, 591218950450,
  0, 728121033010, 0, 0, 0, 0, 0, 434884937635, 0,
  591218950435, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 588967999060, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 582658233430, 654885131350, 719560315990, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 0, 0, 0,
  39252878657, 0, 0, 0, 13226113170, 18630613554, 23211909906, 0, 31763544722,
  36951184402, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22568077219, 0,
  31763540387, 36951184403, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 0, 36813043284, 39212185172, 43798525524, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36416139589, 40930320709, 44972519749, 0, 0, 0,
  0, 0, 0, 32365548630, 36409840726, 40930317398, 44972512342, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44934894377, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2300777558, 0, 2837648470, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group22_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22300142354959, group22_pathWords23, 3, [5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group22_pathWords23.checked 22300142354959 = true from checked_of_cells (cells := group22_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w30565, none, some w76, none, some w13, none, none,
  none, some w2, none, none, none, some w75, none, some w12, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, some w1857, none, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w31491, some w126, some w32733,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1804, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, none, some w291, none, none, none, some w837,
  none, some w41, none, none, none, some w51, none, none, none, some w3283, none, some w204,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5271, none, some w474, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w37,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4528, none, some w996,
  none, none, none, some w250, none, some w2663, none, none, none, some w3129, none, none,
  none, some w1021, none, some w6876, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w24333, none, some w25409,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group22_pathWords24 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434926749985, 0, 591218950945, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 588967999060, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582658110550, 654885069910, 719560193110, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726406551160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 0, 18630611505, 0, 0, 0, 36951184417,
  0, 45507564577, 0, 0, 0, 18630613554, 0, 0, 0,
  36951184434, 0, 45507564594, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 36813043284, 0, 43798525524, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609647153, 0, 1164419873, 0, 0, 0,
  2271560481, 0, 2808431393, 0, 0, 0, 1164419858, 0, 0,
  0, 2271560466, 0, 2808431378, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2276008244, 0, 2810782004, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group22_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22300142354999, group22_pathWords24, 2, [0, 1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group22_pathWords24.checked 22300142354999 = true from checked_of_cells (cells := group22_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2178, none, some w147, none, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1026,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w30531,
  none, some w10440, none, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w31513, some w126, some w3444,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w26071, some w291, some w14, none, some w820, some w837,
  some w79, some w41, none, none, some w436, some w51, some w15, some w26660, some w1413, some w7932, some w10277, some w1132,
  none, none, none, some w134, none, some w3528, none, some w27864, some w16, some w29631, none, none,
  none, none, some w73, some w22, some w6117, some w10252, some w1225, some w1131, none, none, none, none,
  none, some w400, some w21, some w6133, some w583, some w588, none, none, none, none, none, none,
  some w479, some w27863, some w6941, some w29630, none, none, none, none, none, none, none, some w662,
  some w35, some w8599, none, none, none, none, none, none, none, none, some w711, some w2506,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w12689,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w25411
]
private def group22_pathWords25 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434908985905, 0, 591218950705, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 283826948515, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 434121443620,
  0, 591218938660, 0, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 589019822710, 654885069910, 700436355190, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 15695684689, 18630611505, 23211909921, 0, 31763634737, 36951184417,
  40926265905, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 27132590226, 32373937474,
  36951183666, 40930317634, 45507563826, 0, 0, 0, 18630611475, 0, 27792655635,
  0, 36416144659, 40926265875, 44972524819, 0, 0, 0, 0, 23211909924,
  27793174820, 31760558372, 36951183652, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 36810499941, 40930316869, 43774478181, 0, 0, 0,
  0, 0, 0, 32373940566, 36416139606, 40930320726, 44972519766, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41390589287, 43777272199, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 45402379896,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2808419108, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2810782038
]⟩

private def group22_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22300142355031, group22_pathWords25, 3, [3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group22_pathWords25.checked 22300142355031 = true from checked_of_cells (cells := group22_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w2178, none, some w147, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, some w1857, none, some w135, none, none, none, none, none, some w4, some w211, some w31509,
  some w2840, some w1680, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w26635, some w820, some w837,
  some w79, some w41, none, none, some w17, some w359, some w15, none, none, none, none, none,
  none, none, none, some w134, some w2330, some w4147, none, some w5561, some w16, some w445, none, none,
  none, none, some w73, some w22, none, some w5271, some w4362, some w474, none, none, none, none,
  none, some w87, some w21, some w27904, some w583, some w3069, none, none, none, none, none, none,
  some w321, some w471, some w4175, none, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5767, none, none, none, none, some w1843, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w25414
]
private def group22_pathWords26 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 434908985905, 0, 591218950705, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 588967999060, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 588967999045, 654885069925, 700391650885, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 26887092785, 31763634737, 36951184417,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 22657143315, 27181811619,
  0, 36951179795, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36813043284, 39212185172, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36813043269, 40930316869, 43798525509, 0, 0, 0,
  0, 0, 0, 32373936710, 36409779286, 40930316870, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416078113, 0, 0,
  0, 0, 2844222497, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2810782821
]⟩

private def group22_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22300142363159, group22_pathWords26, 3, [0, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group22_pathWords26.checked 22300142363159 = true from checked_of_cells (cells := group22_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2178, none, some w147, none, some w11, none, none,
  none, some w2, none, none, none, some w745, none, none, none, none, none, none,
  none, some w859, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, some w311, none, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w8707, some w126, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w3732, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w5234, some w291, some w14, none, some w820, some w837,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, none, some w1694, none,
  none, none, none, some w134, some w1741, some w5532, none, some w4594, some w16, some w4827, none, none,
  none, none, some w73, some w22, none, some w2980, some w928, some w4014, none, none, none, none,
  none, some w87, some w21, some w15247, some w583, some w1241, none, none, none, none, none, none,
  some w96, some w471, some w1200, some w1390, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w4012, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23821, none, some w1223,
  none, some w4759, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2658, none, some w25376, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group22_pathWords27 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434908985905, 0, 591218950705, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 0, 0, 0, 0, 0, 0, 434900535715, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591213569110, 654885069910, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700472181400, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15722632817, 18630611505, 23211909921, 0, 31763634737, 36951184417,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 41390925122, 0, 0, 0, 0, 18630611475, 22583675299, 27181811475,
  0, 36813760275, 40926265875, 45403694867, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36812453460, 41391584852, 45402388052, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36950848069, 40930316869, 45507228229, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40920884310, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43779511337, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1698830243, 0, 2271560211, 0, 2808431123, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2266178646, 0, 2803049558, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group22_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22300142387735, group22_pathWords27, 3, [2, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group22_pathWords27.checked 22300142387735 = true from checked_of_cells (cells := group22_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2178, none, some w147, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w155,
  none, some w1857, none, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w820, some w837,
  some w79, some w41, none, none, some w17, some w273, some w15, some w303, none, none, none, none,
  none, none, none, some w134, none, some w4147, none, some w3846, some w16, some w333, none, none,
  none, none, some w432, some w22, none, some w5271, some w4362, some w474, none, none, none, none,
  none, some w87, some w21, some w6133, some w583, some w588, none, none, none, none, none, none,
  some w96, some w471, some w1068, some w2899, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, some w149, none, some w11138, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6391, none, some w24359, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2526
]
private def group22_pathWords28 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434908985905, 0, 591218950705, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 588967999060, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 31763634737, 36951184417,
  40926265905, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 0, 27181811619,
  0, 36951114259, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 36813043284, 39212185172, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36810499941, 40930316869, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 43774478166, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 1737073441, 0,
  2309444641, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1702506788, 0, 2300815188, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275615830
]⟩

private def group22_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22300142879255, group22_pathWords28, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group22_pathWords28.checked 22300142879255 = true from checked_of_cells (cells := group22_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2178, some w143, some w147, some w2403, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w664,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, some w1857, some w62, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4768, some w14, some w5250, some w820, some w837,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, none, none, none,
  none, none, none, some w134, some w3269, some w4147, some w248, some w1159, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w7361, some w584, some w326, none, none, none, none,
  none, some w87, some w21, some w6133, some w583, some w588, none, none, none, none, none, none,
  some w96, some w471, some w1068, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, none, none, some w751, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17494, some w2433, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w7811
]
private def group22_pathWords29 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434908985905, 508218087985, 591218950705, 653444676145,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298091905555, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 588967999060, 662249698900, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630744097, 23211909921, 27181742641, 31763634737, 36951184417,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 23213998611, 27181811619,
  31763630499, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 34917217876, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36810499941, 40930316869, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 0, 0,
  2271560241, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2184869460, 2558144804, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2591446056
]⟩

private def group22_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22300146549271, group22_pathWords29, 3, [0, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group22_pathWords29.checked 22300146549271 = true from checked_of_cells (cells := group22_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w30103, some w1, some w3, some w4837, some w30576, some w132, some w147, some w4034, some w11, none, none,
  none, some w2, none, none, some w131, none, some w4033, none, none, none, none, none,
  some w3703, some w30575, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, some w1857, none, some w135, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, some w1679, none, none,
  none, none, none, none, none, none, some w31771, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w14, some w5251, some w3660, some w5551,
  some w79, some w41, none, none, some w17, some w51, some w15, some w5805, some w708, some w5550, some w11476, none,
  none, none, none, some w134, some w26407, some w6116, some w1742, some w1159, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w5271, some w4362, some w474, none, none, none, none,
  none, some w87, some w21, some w7900, some w583, some w734, none, none, none, none, none, none,
  some w96, some w471, some w1068, some w3412, none, none, none, none, none, none, none, some w115,
  some w35, some w4823, none, none, none, none, none, none, none, none, some w28286, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3259, none, none, some w4547, none, none, none,
  none, none, none, none, none, none, some w612
]
private def group22_pathWords30 : PathTable 10 := ⟨#[
  0, 178313919025, 251665994785, 298089816865, 371423986225, 435007689265, 508224447265, 591218950705, 653999448865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  653999448850, 0, 0, 0, 0, 0, 371423986195, 435007689235, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 588967999060, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700391638375, 0, 0,
  0, 0, 0, 0, 0, 0, 627394962760, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23211909921, 27187979041, 31764025905, 35524158241,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27187979026, 31764027954,
  35524158226, 40874965554, 0, 0, 0, 0, 18630611475, 22690828819, 27826602515,
  31764025875, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36813043284, 39212185172, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 35468322661, 40930316869, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 43774477398, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43798512999, 0,
  0, 0, 0, 0, 0, 0, 0, 39252878664, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1738740293, 0, 0, 2558145093, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830
]⟩

private def group22_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22300159132183, group22_pathWords30, 3, [4, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group22_pathWords30.checked 22300159132183 = true from checked_of_cells (cells := group22_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w30552, none, some w147, none, some w11, none, none,
  none, some w2, none, none, none, some w31501, none, some w1103, none, none, none, none,
  none, some w30551, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, some w15640, none, some w461, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w31490, some w126, some w32732,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1739, some w139, some w14, none, some w2539, some w837,
  some w79, some w41, none, none, some w1268, some w683, some w15, none, none, none, some w28258, none,
  none, none, none, some w678, some w26371, none, some w2333, some w1159, some w16, some w92, none, none,
  none, none, some w1320, some w22, none, some w15205, some w28241, some w1746, none, none, none, none,
  none, some w1479, some w21, some w27861, some w583, some w29628, none, none, none, none, none, none,
  some w1502, some w471, some w1068, some w29627, none, none, none, none, none, none, none, some w1467,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w1505, some w37,
  none, none, none, none, none, none, none, none, none, some w29606, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w11125, none, some w3265, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group22_pathWords31 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434902825105, 0, 591218950705, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 588740257090,
  0, 700507972930, 0, 0, 0, 0, 0, 434900666275, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 588716340820, 0, 700643309140, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582657188950, 654885069910, 719559271510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13494548625, 18630613553, 23211909921, 0, 31763610257, 36951184417,
  40926265905, 45507564577, 0, 0, 13313205570, 18630611250, 23211909906, 0, 0,
  0, 38984443202, 0, 0, 0, 0, 18630611235, 22583805859, 0,
  31763601827, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 0, 36796266068, 38960526932, 43781748308, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 36416074309, 40930316869, 44972454469, 0, 0, 0,
  0, 0, 0, 32364504150, 36409779286, 40930321494, 44972450902, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44934898457, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2299733078, 0, 2836603990, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group22_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299873919511, group22_pathWords31, 3, [5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group22_pathWords31.checked 22299873919511 = true from checked_of_cells (cells := group22_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, none, none, some w15641, none, some w579, none, none, none, none,
  none, none, none, some w1135, none, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w13379, some w978, some w13474,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w130, some w116, some w14, none, none, some w27941,
  none, some w2765, none, none, some w613, some w121, some w15, none, none, some w1903, some w28331, some w88,
  none, none, none, none, none, none, none, some w1744, some w123, some w93, none, none,
  none, none, some w656, some w82, none, none, none, none, none, none, none, none,
  none, some w773, some w86, some w15202, some w1726, some w15435, none, none, none, none, none, none,
  some w832, some w1551, some w4606, some w15434, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w15427, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6061, some w1165, some w2383, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w7800, some w1141, none, none, none, none, none, none, none, none,
  none, some w17857
]
private def group22_pathWords32 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 0, 589391352850,
  0, 702637560850, 0, 0, 0, 0, 0, 0, 0,
  591218950435, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 582659216470, 654885131350, 719561299030, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 15729124673, 18630611745, 23211909921, 0, 0, 36836959553,
  0, 43914847553, 0, 0, 15442793490, 18630611730, 23211909906, 0, 0,
  36951184402, 39635538962, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 36951184403, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36416201029, 40930320709, 44972581189, 0, 0, 0,
  0, 0, 0, 32366531670, 36409840726, 40930317398, 44972577878, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44934894137, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2301760598, 2586973270, 2838631510, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2467583608,
  2736019064, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2808430905
]⟩

private def group22_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22300679225871, group22_pathWords32, 3, [5, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group22_pathWords32.checked 22300679225871 = true from checked_of_cells (cells := group22_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w976, none, some w1134, none, some w11, none, none,
  some w26, some w2, some w285, some w975, none, some w1133, none, some w50, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w1858,
  none, some w825, none, none, none, none, none, none, some w34, none, some w978, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w4331, some w10143, some w320, some w837,
  some w4171, some w41, none, none, some w17, some w51, some w4566, some w7864, some w328, some w1903, some w4363, some w88,
  none, none, none, none, some w280, none, none, some w1744, some w16, some w93, none, none,
  none, none, some w201, some w82, none, none, none, none, none, none, none, none,
  none, some w239, some w86, some w27943, some w1726, some w3172, none, none, none, none, none, none,
  some w232, some w1551, some w4606, some w1770, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4536, none,
  none, some w894, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9133
]
private def group22_pathWords33 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 435025322785, 0, 589574939425, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 435025322770, 0, 589574939410,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 589519103845, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654885131350, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 22708462369, 27189082673, 31764095777, 36951184417,
  39819125537, 45507564577, 0, 0, 15729124674, 18630613554, 22708462354, 27189082674, 31764095762,
  36951184402, 39819125522, 45507564562, 0, 0, 0, 0, 23211885075, 0,
  0, 36951184403, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36844054373, 40930320709, 43776575333, 0, 0, 0,
  0, 0, 0, 32373937238, 36409840726, 40930317398, 43789883510, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450742802, 0,
  0, 2271559986, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2275615045
]⟩

private def group22_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22301752967711, group22_pathWords33, 3, [1, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group22_pathWords33.checked 22301752967711 = true from checked_of_cells (cells := group22_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w976, none, some w1134, none, some w5915, none, none,
  some w26, some w2, none, some w975, none, some w1133, none, some w50, none, none, none, some w476,
  none, some w30534, none, some w1135, none, some w56, none, none, none, none, some w27, some w109,
  none, some w6567, none, some w580, none, none, none, none, none, some w31, none, some w19665,
  none, some w825, none, none, none, none, none, none, some w34, some w31495, some w978, some w32737,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w4212, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w82, none, some w13059, none, some w920, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w27868, none, some w29636, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7427,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1569, none, some w3379, none, some w10077,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w8417, none, some w12709, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1581
]
private def group22_pathWords34 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 435025322785, 0, 589574939425, 0,
  700707211585, 0, 0, 251665994770, 298089816850, 0, 435025322770, 0, 589574939410,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 434350163875, 0,
  591218950435, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  0, 591218942740, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 589503375205, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 582660207190, 654885131350, 719562289750, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726943291000, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793175060, 0, 36951183892, 0, 45507564052, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36416262742, 0, 44972642902, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45433902712,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073428, 0, 2271552276, 0, 2808423188, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275611222, 0, 2839622230, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735887992
]⟩

private def group22_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22301752967823, group22_pathWords34, 2, [3, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group22_pathWords34.checked 22301752967823 = true from checked_of_cells (cells := group22_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w976, none, some w1134, none, some w11, none, none,
  none, some w2, none, some w975, none, some w1133, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w109,
  none, some w2558, none, some w4432, none, none, none, none, none, some w4, none, some w1858,
  none, some w178, none, none, none, none, none, none, some w5, some w31530, some w126, some w2848,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w25821, none, some w4988, none, some w5536, none, some w837,
  none, none, none, none, none, some w51, none, some w7864, none, some w10226, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w22, none, some w5825, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w471, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4528, none, some w996,
  none, some w1917, none, some w24335, none, none, none, none, none, some w3129, none, some w3376,
  none, some w17591, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, some w9140, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w8417
]
private def group22_pathWords35 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 435025322785, 0, 589574939425, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 435025322770, 0, 589574939410,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 581517261460, 0, 700387326100, 0, 0, 0, 0, 0,
  444690797125, 0, 589519103845, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 589570325110, 654885069910, 700387203190, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10009213489, 0, 19737760305, 0, 27792790065, 0, 36951184417,
  0, 0, 0, 0, 0, 18630613554, 0, 27189082674, 0,
  36848433714, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793174820, 0, 36344838804, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36409779286, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609647153, 0, 1164419873, 0, 1699324705, 0,
  2276017441, 0, 0, 0, 0, 0, 1164419858, 0, 1699324690,
  0, 2309449026, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 2309448996, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275611222
]⟩

private def group22_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22301752967831, group22_pathWords35, 2, [0, 1, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group22_pathWords35.checked 22301752967831 = true from checked_of_cells (cells := group22_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w976, none, some w1134, none, some w2776, none, none,
  none, some w2, none, some w975, none, some w1133, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, some w630, none, some w67, none, none, none, none, none, some w4, none, some w1858,
  none, some w178, none, none, none, none, none, none, some w5, some w19662, some w126, some w19912,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1665, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w2877, some w4136, some w2804, some w4331, some w3154, some w320, some w18652,
  some w4171, some w19189, none, none, some w17, some w2879, some w4566, some w3271, some w328, some w18651, some w4363, some w19188,
  none, none, none, none, some w280, none, none, some w1159, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w3847, some w162, some w365, none, none, none, none,
  none, some w3394, some w21, some w18649, some w583, some w19186, none, none, none, none, none, none,
  some w3835, some w18650, some w1068, some w19187, none, none, none, none, none, none, none, some w3667,
  some w35, some w3415, none, none, none, none, none, none, none, none, some w4169, some w6528,
  none, none, none, none, none, none, none, none, none, some w19175, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17614, some w427, none, none, none, none, none, none, none, none,
  none, some w25394
]
private def group22_pathWords36 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 435025322785, 0, 589574939425, 0,
  701530412065, 0, 0, 0, 298089816850, 0, 435025322770, 0, 589574939410,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591218946340, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 589519103845, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 582660264790, 654885069910, 719562347350, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726958036600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9823544625, 14335644705, 19737760545, 22708462369, 27792790305, 31764095777, 36416279329,
  39819125537, 44972659489, 0, 0, 15729124674, 19737760530, 22708462354, 27792790290, 31764095762,
  36416279314, 39819125522, 44972659474, 0, 0, 0, 0, 23211885075, 0,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36951184164, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27792777525, 32373936709, 36416266549, 40930316869, 44972646709, 0, 0, 0,
  0, 0, 0, 32367579990, 36416267094, 40930321494, 44972647254, 0, 0,
  0, 0, 0, 0, 0, 36844942695, 41390589287, 45434877287, 0,
  0, 0, 0, 0, 0, 0, 0, 39763269240, 45435016824,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44934828617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2485343864,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2808427081
]⟩

private def group22_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22301752967959, group22_pathWords36, 3, [7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group22_pathWords36.checked 22301752967959 = true from checked_of_cells (cells := group22_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w19406, some w976, none, some w1134, none, some w11, none, none,
  none, some w2, some w19405, some w975, none, some w1133, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w1858,
  some w2840, some w178, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w4331, some w18262, some w320, some w18683,
  some w4171, some w41, none, none, some w17, some w359, some w4566, some w18261, some w328, some w18682, some w4363, none,
  none, none, none, none, some w280, none, none, some w5561, some w16, some w445, none, none,
  none, none, some w73, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, some w11424, some w583, some w1168, none, none, none, none, none, none,
  some w321, some w471, some w4175, some w918, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2660, some w4547, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4756
]
private def group22_pathWords37 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370600813345, 435025322785, 0, 589574939425, 0,
  728121033265, 0, 0, 0, 298089816850, 370600813330, 435025322770, 0, 589574939410,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 589519103845, 654885069925, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 22708462369, 27003429665, 31764095777, 36849558305,
  39819125537, 45507564577, 0, 0, 15729124674, 18916942610, 22708462354, 27003429650, 31764095762,
  36849558290, 39819125522, 0, 0, 0, 0, 0, 23211885075, 0,
  0, 36951179795, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36409779301, 40930316869, 43793352549, 0, 0, 0,
  0, 0, 0, 32373936710, 36409779286, 40930316870, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2275611205, 2558145093, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586986104
]⟩

private def group22_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22301752975895, group22_pathWords37, 3, [4, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group22_pathWords37.checked 22301752975895 = true from checked_of_cells (cells := group22_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w976, none, some w1134, none, none, none, none,
  some w26, some w2, none, some w975, none, some w1133, none, some w50, none, none, none, none,
  none, some w458, none, some w1135, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, none, none, none, none, none, none, some w31, none, some w19665,
  none, some w825, none, none, none, none, none, none, some w34, some w5622, some w978, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w3094, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4133, some w4327, some w139, some w4331, some w4994, some w320, some w5272,
  some w4171, some w7988, none, none, none, some w51, some w4566, some w7864, some w328, some w1903, some w4363, some w88,
  none, none, none, none, some w3146, some w3656, none, some w3538, some w123, some w3688, none, none,
  none, none, some w201, some w82, none, some w407, some w343, none, none, none, none, none,
  none, some w239, some w86, some w7381, some w1726, some w929, none, none, none, none, none, none,
  some w232, some w1551, some w774, some w943, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w3684, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1866, some w1165, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24570
]
private def group22_pathWords38 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 435025322785, 0, 589574939425, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 435025322770, 0, 589574939410,
  0, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  591218950435, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 589503375205, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 591214613590, 654885131350, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700389414040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575190577, 15724799777, 18630613553, 22708462369, 27189080625, 31764095777, 36848431665,
  39819125537, 45438366257, 0, 0, 0, 18630613554, 22708462354, 27189082674, 31764095762,
  36951184402, 39819125522, 45507564562, 0, 0, 0, 0, 23211884835, 27189080595,
  0, 36848431635, 40926265635, 45438366227, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36950913349, 40930320709, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36409840726, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774338377, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2267223126, 2586973270, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2484222584
]⟩

private def group22_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22301753033231, group22_pathWords38, 3, [5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group22_pathWords38.checked 22301753033231 = true from checked_of_cells (cells := group22_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w976, none, some w1134, none, some w11, none, none,
  none, some w2, none, some w975, none, some w1133, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, none, none, none, none, none, none, some w4, none, some w1858,
  none, some w178, none, none, none, none, none, none, some w5, some w2309, some w126, some w3731,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w3094, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4133, some w4327, some w139, some w4331, some w4994, some w320, some w837,
  some w4171, some w41, none, none, some w17, some w51, some w4566, some w7864, some w328, some w10226, some w4363, none,
  none, none, none, none, some w280, some w3656, none, some w3538, some w16, some w3688, none, none,
  none, none, some w73, some w22, none, some w407, some w343, none, none, none, none, none,
  none, some w87, some w21, some w3987, some w583, some w5580, none, none, none, none, none, none,
  some w96, some w471, some w1068, some w5582, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w3684, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2526, some w612, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w14676
]
private def group22_pathWords39 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 435025322785, 0, 589574939425, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 435025322770, 0, 589574939410,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 589519103845, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 580378072150, 654885069910, 700389561430, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700389414040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575190577, 15724799777, 18630613553, 22708462369, 27189080625, 31764095777, 36951184417,
  39819125537, 45507564577, 0, 0, 15729124674, 18630613554, 22708462354, 27189082674, 31764095762,
  36848433714, 39819125522, 0, 0, 0, 0, 0, 23211885075, 27189080595,
  0, 36848431635, 40926265875, 45438366227, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36273629509, 40930316869, 43774347589, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 43796436054, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774338377, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275615830, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2485205624
]⟩

private def group22_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22301753033239, group22_pathWords39, 3, [5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group22_pathWords39.checked 22301753033239 = true from checked_of_cells (cells := group22_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w976, none, some w1134, none, some w11, none, none,
  none, some w2, none, some w975, none, some w1133, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, none, none, none, none, none, none, some w4, none, some w1858,
  none, some w178, none, none, none, none, none, none, some w5, some w31526, some w126, some w2230,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w4331, some w2972, some w320, some w27955,
  some w4171, some w41, none, none, some w17, some w273, some w4566, some w2971, some w328, some w27954, some w4363, none,
  none, none, none, none, some w280, some w2595, none, some w3846, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, some w13015, some w583, some w1168, none, none, none, none, none, none,
  some w96, some w471, some w1068, some w4013, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, some w4528, none, none,
  none, some w1917, none, some w11138, none, none, none, none, none, none, none, some w3376,
  none, some w24388, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2526
]
private def group22_pathWords40 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 435025322785, 0, 589574939425, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 435025322770, 0, 589574939410,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 589519103845, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 589519103830, 654885069910, 700386477910, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 22708462369, 27737563937, 31764095777, 36848509729,
  39819125537, 45507564577, 0, 0, 15729124674, 18648507154, 22708462354, 27737563922, 31764095762,
  36848509714, 39819125522, 0, 0, 0, 0, 0, 23211885075, 27238416915,
  0, 36951114259, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36845102949, 40930316869, 43793352549, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 43793352534, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609647153, 0, 0, 0, 1699324705, 0,
  2309444641, 0, 0, 0, 0, 0, 0, 0, 1699324690,
  0, 2303031858, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275615830
]⟩

private def group22_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22301753491991, group22_pathWords40, 3, [0, 1, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group22_pathWords40.checked 22301753491991 = true from checked_of_cells (cells := group22_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1228, some w976, some w132, some w1134, some w4034, some w11, none, none,
  none, some w2, some w1227, some w975, some w131, some w1133, some w4033, none, none, none, none, none,
  some w3703, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w1858,
  some w196, some w178, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w4331, some w5251, some w320, some w5551,
  some w4171, some w41, none, none, some w17, some w51, some w4566, some w5805, some w328, some w5550, some w4363, none,
  none, none, none, none, some w280, some w6116, none, some w1159, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, some w7900, some w583, some w734, none, none, none, none, none, none,
  some w96, some w471, some w1068, some w918, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2660, some w4547, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w14676
]
private def group22_pathWords41 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371385279265, 435025322785, 508224447265, 589574939425, 653999448865,
  728121033265, 0, 0, 0, 298089816850, 371385279250, 435025322770, 508224447250, 589574939410,
  653999448850, 0, 0, 0, 0, 0, 371423986195, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 589519103845, 662249441125, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 22708462369, 27187979041, 31764095777, 35524158241,
  39819125537, 45507564577, 0, 0, 15729124674, 18630613554, 22708462354, 27187979026, 31764095762,
  35524158226, 39819125522, 0, 0, 0, 0, 0, 23211885075, 27826602515,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 35468322661, 40930316869, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2275611205, 2558145093, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2485205624
]⟩

private def group22_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22301769744919, group22_pathWords41, 3, [4, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group22_pathWords41.checked 22301769744919 = true from checked_of_cells (cells := group22_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w976, none, some w1134, none, some w11, none, none,
  none, some w2, none, some w975, none, some w1133, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, some w1857, none, some w135, none, none, none, none, none, some w4, none, some w1858,
  none, some w178, none, none, none, none, none, none, some w5, some w15639, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1381, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w14871, some w14888, some w291, some w4331, some w10143, some w320, some w837,
  some w4171, some w41, none, none, some w17, some w51, some w4566, some w7864, some w328, some w10226, some w4363, none,
  none, none, none, some w134, some w280, some w4147, none, some w1574, some w16, some w15430, none, none,
  none, none, some w73, some w22, none, some w5271, some w4362, some w474, none, none, none, none,
  none, some w87, some w21, some w15197, some w583, some w588, none, none, none, none, none, none,
  some w96, some w471, some w1068, some w918, none, none, none, none, none, none, none, some w115,
  some w35, some w2346, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2526, some w612, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w14676
]
private def group22_pathWords42 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 435025322785, 0, 589574939425, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 435025322770, 0, 589574939410,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 588967999060, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 589519103845, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 582556488790, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700391380600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11078629937, 15693334817, 18630611505, 22708462369, 27189082673, 31764095777, 36951184417,
  39819125537, 45507564577, 0, 0, 15729124674, 18630613554, 22708462354, 27189082674, 31764095762,
  36848433714, 39819125522, 0, 0, 0, 0, 18630611475, 23211885075, 27181811619,
  0, 36344992275, 40926265875, 44934926867, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36813043284, 39212185172, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36409780549, 40930316869, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774461287, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275615830, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2485205624
]⟩

private def group22_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22302289838615, group22_pathWords42, 3, [5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group22_pathWords42.checked 22302289838615 = true from checked_of_cells (cells := group22_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w30627, none, some w147, none, some w11, none, none,
  some w26, some w2, some w285, some w30626, none, some w1028, none, some w50, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w27, some w11669,
  none, some w11711, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w4413, some w978, some w1170,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w5515, none, some w4138, some w14, some w4149, none, none,
  none, none, none, none, none, some w4328, some w15, some w4571, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w12842, some w82, none, none, none, none, none, none, none, none,
  none, some w239, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4528, none, some w996,
  some w23784, some w149, none, none, none, none, none, none, none, some w3129, some w23783, some w312,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w9106, some w3646, none, none, none, none,
  none, none, none, none, none, some w11095
]
private def group22_pathWords43 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 436349841985, 0, 591218950705, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 436349841730, 0, 591218950450,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558740, 436349841940,
  0, 589861368340, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 589821983350, 654885131350, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9757555249, 0, 18681930529, 23211909921, 27271865121, 0, 0,
  0, 0, 0, 0, 0, 18681930514, 23211909906, 27271865106, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 24032981524,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793174853, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609647153, 0, 1164419873, 1502061345, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 1164419858, 1502061330, 1737073426,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450848788, 1704604180, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1738744133
]⟩

private def group22_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22303900451359, group22_pathWords43, 2, [0, 1, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group22_pathWords43.checked 22303900451359 = true from checked_of_cells (cells := group22_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w19479, none, some w76, none, some w13, none, none,
  none, some w2, none, none, none, some w75, none, some w12, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w3183,
  none, some w3084, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w4413, some w126, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w5515, some w5233, some w4138, some w14, some w1025, some w3398, some w13006,
  some w80, some w13211, none, none, some w17, some w4328, some w15, some w1043, none, some w13005, some w85, some w13210,
  none, none, none, none, none, some w368, none, some w5270, some w16, some w5296, none, none,
  none, none, some w5528, some w22, some w622, some w5556, some w4800, none, none, none, none, none,
  none, some w87, some w21, none, some w583, none, none, none, none, none, none, none,
  some w96, some w471, some w1068, some w1377, none, none, none, none, none, none, none, some w115,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, none, none, some w2663, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12669
]
private def group22_pathWords44 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 436349842465, 0, 591218950945, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 436349841700,
  0, 589861368100, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 589821983350, 654885069910, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9757555249, 15695696929, 18681930529, 23211909921, 27792851745, 31769375777, 36416340769,
  40926266145, 44972720929, 0, 0, 15729124674, 18681930514, 23211909906, 27792851730, 0,
  36416340754, 40926266130, 44972720914, 0, 0, 0, 0, 0, 27792851475,
  0, 36416340499, 40926265875, 44972720659, 0, 0, 0, 0, 24032981284,
  27793174820, 31769375012, 36866335524, 40105554212, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  0, 0, 2808431393, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2739247222
]⟩

private def group22_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22303900451383, group22_pathWords44, 3, [0, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group22_pathWords44.checked 22303900451383 = true from checked_of_cells (cells := group22_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, none, none, none, none,
  some w26, some w2, none, some w600, none, some w1028, none, some w50, none, none, none, some w476,
  none, none, none, some w1135, none, some w56, none, none, none, none, some w27, some w11669,
  none, some w11711, none, some w580, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w31535, some w978, some w1170,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w4138, some w14, some w4149, some w1572, some w4596,
  some w28616, some w1037, none, none, some w12773, some w4328, some w15, some w4571, some w1270, some w4793, some w124, some w88,
  none, none, none, some w26107, none, some w1583, none, some w2297, some w123, some w176, none, none,
  none, none, some w12842, some w82, some w1332, some w13059, some w15275, some w920, none, none, none, none,
  none, some w146, some w86, none, some w1726, none, none, none, none, none, none, none,
  some w159, some w1551, some w2125, some w3170, none, none, none, none, none, none, none, some w200,
  some w113, some w2172, none, none, none, none, none, none, none, none, some w234, some w114,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3646, none, none, none, some w25424,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w10065
]
private def group22_pathWords45 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690797650, 0, 591218950450,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 0, 0,
  591218950435, 0, 728121032995, 0, 0, 0, 0, 371390558740, 436349841940,
  0, 589861368340, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 589821000310, 654885131350, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18681930529, 23211909921, 27271865121, 32373941569, 36866335521,
  40930321729, 45507564081, 0, 0, 15695696914, 18681930514, 23211909906, 27271865106, 32373937234,
  36866335506, 40926265650, 45507564562, 0, 0, 0, 17487726499, 0, 27792851235,
  0, 36951183891, 40926265635, 45507564051, 0, 0, 0, 0, 24032981524,
  27793175060, 31769375252, 36951183892, 40105554452, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 40930320709, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36409840726, 40930316886, 43774220406, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41391572327, 43789867399, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704604180, 0, 0, 0, 2810794516, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2737150070
]⟩

private def group22_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22303900451471, group22_pathWords45, 3, [3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group22_pathWords45.checked 22303900451471 = true from checked_of_cells (cells := group22_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w147, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w3183,
  none, some w630, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w4413, some w126, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w5515, some w5233, some w4138, some w14, some w4149, some w281, some w1707,
  some w4810, some w141, none, none, some w17, some w4328, some w15, some w4571, none, some w1706, none, some w142,
  none, none, none, none, none, some w368, none, some w5270, some w16, some w5296, none, none,
  none, none, some w5528, some w3272, some w622, some w27872, some w162, some w29639, none, none, none, none,
  none, some w87, some w21, none, some w583, none, none, none, none, none, none, none,
  some w96, some w471, some w1068, some w1377, none, none, none, none, none, none, none, some w115,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, some w4749, none, some w24336, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1684, none, some w1476, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2526
]
private def group22_pathWords46 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 591218950705, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 436349841700,
  0, 591218946340, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 589821983350, 654885069910, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9757555249, 15695696929, 18681930529, 23211909921, 27271865121, 32373953569, 36951184161,
  40930333729, 45507564321, 0, 0, 15729124674, 18681930514, 23211909906, 27271865106, 0,
  36951184146, 0, 45507564306, 0, 0, 0, 0, 0, 27792851475,
  0, 36416340499, 40926265875, 44972720659, 0, 0, 0, 0, 24032981284,
  27792847140, 31769375012, 36416336164, 40926261540, 44972716324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 1737052961, 0,
  2276021025, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704603940, 0, 2271555876, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275615830
]⟩

private def group22_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22303900451607, group22_pathWords46, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group22_pathWords46.checked 22303900451607 = true from checked_of_cells (cells := group22_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w30504, none, some w147, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w3183,
  some w72, some w3084, some w746, some w3730, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w4413, some w126, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w5515, some w5233, some w4138, some w14, some w4149, some w6463, some w4596,
  some w79, some w41, none, none, some w17, some w4328, some w15, some w4571, none, some w4793, none, none,
  none, none, none, some w3387, some w319, some w368, none, some w5270, some w16, some w5296, none, none,
  none, none, some w5528, some w22, some w622, some w5556, some w4800, some w6961, none, none, none, none,
  none, some w87, some w21, some w5013, some w583, some w6512, none, none, none, none, none, none,
  some w96, some w471, some w1068, some w1377, none, none, none, none, none, none, none, some w115,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1684, none, none, none, some w25426,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w25425
]
private def group22_pathWords47 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 422074415665, 0, 591218950705, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 436349841700,
  517982987860, 589861368100, 654885070420, 700388444500, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 589821983350, 654885069910, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9757555249, 15695696929, 18681930529, 23211909921, 27271865121, 31713499697, 36866335521,
  40926265905, 45507564577, 0, 0, 15729124674, 18681930514, 23211909906, 27271865106, 0,
  36866335506, 0, 0, 0, 0, 0, 18681913875, 22588918179, 27792851475,
  0, 36416340499, 40926265875, 44972720659, 0, 0, 0, 0, 24032981284,
  27793174820, 31769375012, 36866335524, 40105554212, 43795319124, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36341627541, 40930316869, 43774277781, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704603940, 0, 0, 0, 2810795556, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2810795046
]⟩

private def group22_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22303900453399, group22_pathWords47, 3, [3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group22_pathWords47.checked 22303900453399 = true from checked_of_cells (cells := group22_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w30515, some w59, some w4029, some w388, some w4435, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w3183,
  none, some w31497, none, some w32739, none, none, none, none, none, some w4, none, some w118,
  none, some w18, none, none, none, none, none, none, some w5, some w31496, some w126, some w32738,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w2928, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4149, none, some w27874,
  some w79, some w29641, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w27873, some w1068, some w29640, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w5279, some w6182,
  none, none, none, none, none, none, none, none, none, some w29594, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w5495, some w12598, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w17552, some w612, some w9174, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17622, some w427, none, none, none, none, none, none, none, none,
  none, some w25386
]
private def group22_pathWords48 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 428012557345, 517983327265, 581492626465, 654885409825,
  701816722465, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 436349841700,
  0, 582661583140, 0, 719563665700, 0, 0, 0, 0, 0,
  444690797125, 0, 591218807365, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 582661447990, 654885069910, 719563530550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727260935800, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 27271865121, 0, 36416348961,
  40926265905, 44972729121, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36416340534, 40930321494, 44972720694, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40066168440, 45453817464,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44932605017, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2309448481, 2506597153, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2303992118, 2586911830, 2840863030, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2504144504,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2808292441
]⟩

private def group22_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22303900455447, group22_pathWords48, 2, [0, 5, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group22_pathWords48.checked 22303900455447 = true from checked_of_cells (cells := group22_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, none, none, none,
  some w26, some w2, none, some w636, none, some w1028, none, some w50, none, none, none, none,
  none, some w458, none, some w1135, none, some w56, none, none, none, none, some w27, some w11669,
  none, some w11711, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w5622, some w978, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w17968, some w130, some w4138, some w14, some w4149, none, some w4596,
  some w1299, some w8606, none, none, some w12773, some w4328, some w15, some w4571, none, some w4793, some w124, some w88,
  none, none, none, some w7307, some w767, some w1583, none, some w1744, some w123, some w93, none, none,
  none, none, some w12842, some w82, some w1332, some w6137, some w15275, some w6183, none, none, none, none,
  none, some w239, some w86, some w7381, some w1726, some w929, none, none, none, none, none, none,
  some w232, some w1551, some w774, some w943, none, none, none, none, none, none, none, some w268,
  some w113, some w2172, none, none, none, none, none, none, none, none, some w337, some w5871,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1866, some w1165, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17620
]
private def group22_pathWords49 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434886056050, 0, 591218950450,
  0, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  591218950435, 0, 728121032995, 0, 0, 0, 0, 371390558740, 436349841940,
  0, 589861368340, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591214613590, 654885131350, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9570915649, 15729124673, 18681930529, 23211909921, 27271865121, 0, 36866335521,
  41391973697, 43796436289, 0, 0, 15695696914, 18681930514, 23211909906, 27271865106, 0,
  36866335506, 40926265650, 45507564562, 0, 0, 0, 17489615267, 22567946659, 27792851235,
  0, 36951184403, 40926265635, 45507564563, 0, 0, 0, 0, 24032981524,
  27793175060, 31769375252, 36866302740, 40105554452, 45456237332, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36950913349, 40930320709, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36409840726, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43789867399, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 45453750904,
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
  0, 0, 0, 0, 0, 0, 0, 0, 2504077944
]⟩

private def group22_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22303900516879, group22_pathWords49, 3, [5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group22_pathWords49.checked 22303900516879 = true from checked_of_cells (cells := group22_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w147, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w3183,
  none, some w3084, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w4413, some w126, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w5515, some w5233, some w4138, some w14, some w4149, none, some w4596,
  some w79, some w41, none, none, some w17, some w4328, some w15, some w4571, none, some w4793, none, none,
  none, none, none, none, none, some w368, none, some w5270, some w16, some w5296, none, none,
  none, none, some w5528, some w22, some w622, some w5556, some w4800, some w7417, none, none, none, none,
  none, some w87, some w21, some w284, some w583, none, none, none, none, none, none, none,
  some w96, some w471, some w1068, some w6171, none, none, none, none, none, none, none, some w115,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, some w149, none, some w14644, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1684, none, some w24256, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2526
]
private def group22_pathWords50 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 591218950705, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 436349841700,
  0, 589861368100, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 589821983350, 654885069910, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9757555249, 15695696929, 18681930529, 23211909921, 27271865121, 0, 36866335521,
  40926265905, 45507564577, 0, 0, 15729124674, 18681930514, 23211909906, 27271865106, 0,
  36866335506, 0, 0, 0, 0, 0, 0, 0, 27792851475,
  0, 36416340499, 40926265875, 44972720659, 0, 0, 0, 0, 24032981284,
  27793174820, 31769375012, 36866335524, 40105554212, 43774347604, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 43774347606, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 1737073441, 0,
  2276021281, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704603940, 0, 2267261268, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275615830
]⟩

private def group22_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22303900516887, group22_pathWords50, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group22_pathWords50.checked 22303900516887 = true from checked_of_cells (cells := group22_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w147, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w3183,
  none, some w3084, none, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w4409, some w126, some w3729,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w4864, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w5515, some w5233, some w4138, some w202, some w4149, none, some w27969,
  some w79, some w41, none, none, some w17, some w4328, some w203, some w4571, none, some w27968, none, none,
  none, none, none, none, none, some w368, none, some w5270, some w16, some w5296, none, none,
  none, none, some w5528, some w22, some w622, some w5556, some w4800, none, none, none, none, none,
  none, some w87, some w21, some w1066, some w583, some w7967, none, none, none, none, none, none,
  some w96, some w471, some w1068, some w7420, none, none, none, none, none, none, none, some w115,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w5285, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2526, some w612, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1867
]
private def group22_pathWords51 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 591218950705, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 436349841700,
  0, 589861368100, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 580929169750, 654885069910, 700386347350, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386338200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9757555249, 15695696929, 18681930529, 22675039009, 27271865121, 0, 36864238369,
  40926265905, 45507564577, 0, 0, 15729124674, 18681930514, 22675038994, 27271865106, 0,
  36864238354, 0, 0, 0, 0, 0, 0, 0, 27792851475,
  0, 36416340499, 40926265875, 44972720659, 0, 0, 0, 0, 24032981284,
  27793174820, 31769375012, 36866335524, 40105554212, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 40930316869, 43774146709, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 43793221974, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774146137, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275615830, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911864
]⟩

private def group22_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22303900713495, group22_pathWords51, 3, [5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group22_pathWords51.checked 22303900713495 = true from checked_of_cells (cells := group22_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w4193, some w143, some w147, some w2403, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w664,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w3183,
  none, some w3084, some w62, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w4413, some w126, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4138, none, some w4149, none, some w4596,
  some w79, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w22, none, some w5556, some w4800, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w471, some w1068, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w28391, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, some w149, none, some w14644, some w12598, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1684, none, some w17494, some w2433, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2526, some w612, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24600
]
private def group22_pathWords52 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444567231025, 508218087985, 591218950705, 653444676145,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298091905555, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 436349841700,
  0, 589861368100, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 589821983350, 654885069910, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18681930529, 0, 27271865121, 0, 36866335521,
  40926265905, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793174820, 0, 36866335524, 40105554212, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36409779286, 40930321494, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40105554216, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 1737073441, 0,
  2276021281, 2506597153, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704603940, 0, 2184869460, 2558144804, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275615830, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2506597160
]⟩

private def group22_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22303904645655, group22_pathWords52, 2, [0, 3, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group22_pathWords52.checked 22303904645655 = true from checked_of_cells (cells := group22_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w753, some w1, some w314, none, some w19509, none, some w147, some w38, some w11, none, none,
  none, some w313, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w276, some w19481,
  none, some w3084, none, some w2056, none, none, none, none, none, some w175, none, none,
  none, none, none, none, none, none, none, none, some w179, some w4413, some w180, some w2231,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w144, none, none, none, none, none,
  none, none, none, none, none, some w425, none, none, none, none, none, none,
  none, none, none, none, none, some w17976, some w5233, some w18114, some w2490, some w18306, some w18534, some w4596,
  some w79, some w2302, none, none, some w17, some w18113, some w2489, some w18305, none, some w4793, some w267, some w2397,
  none, none, none, none, none, some w368, none, some w5270, some w16, some w5296, none, none,
  none, none, some w18238, some w2888, some w3532, some w5556, some w3285, some w4624, none, none, none, none,
  none, some w3397, some w2891, none, some w2898, none, none, none, none, none, none, none,
  some w3837, some w471, some w4617, some w2991, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w3852, some w2680,
  none, none, none, none, none, none, none, none, none, some w19181, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6845, none, none, none, some w5506, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7823
]
private def group22_pathWords53 : PathTable 10 := ⟨#[
  0, 156069697585, 251665994785, 298091905825, 0, 445125317665, 0, 591218950705, 662372242465,
  728121033265, 0, 0, 0, 298091905810, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371423981860, 436383265060,
  0, 589861368100, 0, 727300190500, 0, 0, 0, 0, 0,
  445225570885, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 526539367510, 589821983350, 663441450070, 727260936310, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 663410188600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 718958367625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9757685809, 15695696929, 18684019489, 23213998881, 27273954081, 32808457249, 36866335521,
  40926265905, 45456261921, 0, 0, 15729124674, 18684019474, 23213998866, 27273954066, 0,
  36866335506, 41398265154, 45456261906, 0, 0, 0, 0, 0, 27792851475,
  0, 36416340499, 40926265875, 44972720659, 0, 0, 0, 0, 24066404644,
  27826598180, 31769243940, 36866335524, 40105423140, 45456261924, 0, 0, 0, 0,
  0, 27826598469, 32908710469, 0, 41465090629, 0, 0, 0, 0,
  0, 0, 0, 32908715094, 36409779286, 41465095254, 44966159446, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41463136824, 44934897976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44966159449, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1739162401, 0,
  0, 0, 2743686177, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2810389590
]⟩

private def group22_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22303908839959, group22_pathWords53, 3, [0, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group22_pathWords53.checked 22303908839959 = true from checked_of_cells (cells := group22_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w30079, some w1, some w30254, some w4837, some w2554, some w132, some w147, some w4034, some w11, none, none,
  none, some w30253, none, some w2553, some w131, none, some w4033, none, none, none, none, none,
  some w3703, some w30632, none, some w28, none, some w0, none, none, none, none, some w7, some w3183,
  none, some w3084, none, none, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, some w4413, some w126, some w301,
  none, none, none, none, none, none, none, some w6, none, some w4207, none, none,
  none, none, none, none, none, none, some w31809, none, none, none, none, none,
  none, none, none, none, none, some w3325, none, none, none, none, none, none,
  none, none, none, none, none, some w5515, some w5233, some w4138, some w14, some w5251, some w3834, some w5551,
  some w28379, some w41, none, none, some w17, some w4328, some w15, some w5805, some w4344, some w5550, some w28378, none,
  none, none, none, none, some w26579, some w368, some w6121, some w5270, some w16, some w5296, none, none,
  none, none, some w5528, some w22, some w622, some w5556, some w4800, none, none, none, none, none,
  none, some w87, some w21, some w7900, some w583, some w734, none, none, none, none, none, none,
  some w96, some w471, some w1068, some w6170, none, none, none, none, none, none, none, some w115,
  some w35, some w6517, none, none, none, none, none, none, none, none, some w28392, some w37,
  none, none, none, none, none, none, none, none, none, some w6959, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w24194, none, none, some w7285, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group22_pathWords54 : PathTable 10 := ⟨#[
  0, 156922968625, 251665994785, 311744242465, 371423986225, 444602098465, 508224447265, 591218950705, 653999448865,
  728121033265, 0, 0, 0, 311744242450, 0, 444602098450, 508224447250, 0,
  653999448850, 0, 0, 0, 0, 0, 371423986195, 436383269395, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 436349841700,
  0, 589861368100, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 589821983350, 654885069910, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386415975, 0, 0,
  0, 0, 0, 0, 0, 0, 641688867400, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386408025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9757555249, 15695696929, 18681930529, 23211909921, 27187979041, 32285238049, 35524158241,
  40072880929, 45507564577, 0, 0, 15729124674, 18681930514, 23211909906, 27187979026, 32285238034,
  35524158226, 40072880914, 0, 0, 0, 0, 0, 24066408979, 27792851475,
  31769248275, 36416340499, 40926265875, 44972720659, 0, 0, 0, 0, 24032981284,
  27793174820, 31769375012, 36866335524, 40105554212, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 35468322661, 40930316869, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 43774150998, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793290599, 0,
  0, 0, 0, 0, 0, 0, 0, 40105554504, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793282649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2050040918, 0, 0, 2737080662, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group22_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22303917228567, group22_pathWords54, 3, [5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group22_pathWords54.checked 22303917228567 = true from checked_of_cells (cells := group22_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1453, none, some w147, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w218, none, some w28, none, some w0, none, none, none, none, some w7, some w3183,
  some w112, some w3084, some w1016, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w4413, some w126, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w5515, some w5233, some w4138, some w14, some w4149, some w275, some w4596,
  some w4001, some w41, none, none, some w17, some w4328, some w15, some w4571, some w289, some w4793, some w4174, none,
  none, none, none, none, none, some w368, some w3281, some w5270, some w16, some w5296, none, none,
  none, none, some w5528, some w4148, some w622, some w3534, some w4800, none, none, none, none, none,
  none, some w87, some w21, none, some w583, none, none, none, none, none, none, none,
  some w96, some w471, some w1068, some w1069, none, none, none, none, none, none, none, some w115,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2654, none,
  none, some w8394, none, none, none, some w17863, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7781, none, none,
  none, some w4759, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w11188
]
private def group22_pathWords55 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 445225714225, 0, 591218950705, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 445225714195, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 436349841700,
  508292641060, 589861368100, 654285877540, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 589821983350, 654885069910, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9757555249, 15695696929, 18681930529, 23211909921, 27271865121, 31768290081, 36866335521,
  40892867361, 45507564577, 0, 0, 15729124674, 18681930514, 23211909906, 27271865106, 31768290066,
  36866335506, 40892867346, 0, 0, 0, 0, 0, 0, 27792851475,
  32908853779, 36416340499, 40926265875, 44972720659, 0, 0, 0, 0, 24032981284,
  27254206756, 31769375012, 35810586916, 40105554212, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 980833313, 0, 0, 1703387937, 0,
  0, 0, 2810795041, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1736786451, 0, 0, 0, 2808431123, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2737068150
]⟩

private def group22_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22303934005783, group22_pathWords55, 3, [0, 2, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group22_pathWords55.checked 22303934005783 = true from checked_of_cells (cells := group22_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2178, none, some w147, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w3183,
  none, some w3084, none, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w4413, some w126, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w5515, some w5233, some w4138, some w14, some w4149, some w820, some w4596,
  some w79, some w41, none, none, some w17, some w4328, some w15, some w4571, none, some w4793, none, none,
  none, none, none, some w134, none, some w368, none, some w5270, some w16, some w5296, none, none,
  none, none, some w5528, some w22, some w622, some w5556, some w4800, some w474, none, none, none, none,
  none, some w87, some w21, some w6133, some w583, some w588, none, none, none, none, none, none,
  some w96, some w471, some w1068, some w1377, none, none, none, none, none, none, none, some w115,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, some w149, none, some w14644, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1684, none, some w24330, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2526
]
private def group22_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434908985905, 0, 591218950705, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 436349841700,
  0, 589861368100, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 589821983350, 654885069910, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9757555249, 15695696929, 18681930529, 23211909921, 27271865121, 31763634737, 36866335521,
  40926265905, 45507564577, 0, 0, 15729124674, 18681930514, 23211909906, 27271865106, 0,
  36866335506, 0, 0, 0, 0, 0, 18630611475, 0, 27792851475,
  0, 36416340499, 40926265875, 44972720659, 0, 0, 0, 0, 24032981284,
  27793174820, 31769375012, 36866335524, 40105554212, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36810499941, 40930316869, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 1737073441, 0,
  2276021281, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704603940, 0, 2275617108, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275615830
]⟩

private def group22_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22304437322263, group22_pathWords56, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group22_pathWords56.checked 22304437322263 = true from checked_of_cells (cells := group22_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w976, none, some w1134, none, some w11, none, none,
  none, some w2, none, some w975, none, some w1133, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w3183,
  none, some w3084, none, none, none, none, none, none, none, some w4, none, some w1858,
  none, some w178, none, none, none, none, none, none, some w5, some w31489, some w126, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w2404, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w25811, some w5233, some w26295, some w4331, some w4149, some w320, some w4596,
  some w4171, some w41, none, none, some w17, some w26294, some w4566, some w4571, some w328, some w4793, some w4363, none,
  none, none, none, none, some w280, some w368, none, some w5270, some w16, some w5296, none, none,
  none, none, some w5528, some w22, some w622, some w5556, some w4800, none, none, none, none, none,
  none, some w87, some w21, some w13015, some w583, some w1168, none, none, none, none, none, none,
  some w96, some w471, some w1068, some w918, none, none, none, none, none, none, none, some w115,
  some w35, some w5040, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2526, none, some w11177, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group22_pathWords57 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 435025322785, 0, 589574939425, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 435025322770, 0, 589574939410,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 436349841700,
  0, 589861368100, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 589519103845, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 582556469590, 654885069910, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386465400, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9820338737, 15695696929, 19686466337, 22708462369, 27271865121, 31764095777, 36866335521,
  39819125537, 45507564577, 0, 0, 15729124674, 19686466322, 22708462354, 27271865106, 31764095762,
  36866335506, 39819125522, 0, 0, 0, 0, 0, 23211885075, 27792851475,
  0, 36416340499, 40926265875, 44972720659, 0, 0, 0, 0, 24032981284,
  27793174820, 31769375012, 36866335524, 40105554212, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36845102949, 40930316869, 43793352549, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774154087, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275615830, 0, 2735884630, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group22_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22306047934999, group22_pathWords57, 3, [5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group22_pathWords57.checked 22306047934999 = true from checked_of_cells (cells := group22_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w1122, some w1, some w626, some w30451, none, none, some w147, none, some w11, none, none,
  some w26, some w625, some w30450, none, none, some w1028, none, some w50, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w8011, none,
  none, none, none, none, none, none, none, none, none, some w8025, none, some w8052,
  none, none, none, none, none, none, none, none, some w34, none, some w978, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w12790, some w3148, some w26996, some w1297, some w837,
  some w79, some w41, none, none, some w17, some w5799, some w3147, some w26994, some w1846, some w1903, some w124, some w88,
  none, none, none, none, none, none, some w297, some w1744, some w16, some w93, none, none,
  none, none, some w18216, some w12891, none, some w13023, none, none, none, none, none, none,
  none, some w26995, some w1402, some w28002, some w13082, none, none, none, none, none, none, none,
  some w232, some w1551, some w4606, none, none, none, none, none, none, none, none, some w268,
  some w113, some w3548, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23750, none,
  none, some w17562, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9133
]
private def group22_pathWords58 : PathTable 10 := ⟨#[
  0, 156071655985, 251665994785, 298123240225, 371925332545, 0, 0, 591218950705, 0,
  728121033265, 0, 0, 251665994770, 298123240210, 371925332290, 0, 0, 591218950450,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371925332500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  453247181125, 0, 590149263685, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654885131350, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18632702513, 23245333281, 28327948865, 32369885745, 36951184417,
  40926265905, 45507564577, 0, 0, 15729124674, 18632702514, 23245333266, 28327948610, 32369885490,
  36951184402, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  32369885715, 36951184403, 40926265875, 45507564563, 0, 0, 0, 0, 23245333268,
  28327948820, 0, 36884328980, 0, 0, 0, 0, 0, 0,
  0, 28327948613, 31837069637, 36884328773, 40393449797, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36409840726, 40930317398, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43776305543, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1452833330, 0,
  0, 2305270546, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2275615045
]⟩

private def group22_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22308195418655, group22_pathWords58, 3, [1, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group22_pathWords58.checked 22308195418655 = true from checked_of_cells (cells := group22_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w626, none, some w30783, none, some w31556, none, none, none, none,
  some w26, some w625, none, some w30782, none, some w1028, none, some w50, none, none, none, some w30176,
  none, none, none, some w1135, none, some w56, none, none, none, none, some w8011, some w2833,
  none, some w6567, none, some w580, none, none, none, none, none, some w8025, none, some w8052,
  none, none, none, none, none, none, none, none, some w34, none, some w978, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w14864, some w213, some w12790, some w3148, none, some w10180, some w7933,
  some w28416, some w1037, none, none, none, some w5799, some w3147, none, some w1846, some w1903, some w124, some w88,
  none, none, none, none, none, none, some w1817, some w2297, some w123, some w176, none, none,
  none, none, some w18216, some w12891, some w8516, some w13023, some w1116, some w920, none, none, none, none,
  none, some w15058, some w1402, some w15214, some w13082, none, none, none, none, none, none, none,
  some w159, some w1551, some w2125, none, none, none, none, none, none, none, none, some w200,
  some w113, some w3855, none, none, none, none, none, none, none, none, some w234, some w114,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3129, none, none,
  none, some w17562, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3379
]
private def group22_pathWords59 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298123240225, 0, 453247182145, 0, 590149264705, 0,
  0, 0, 0, 251665994770, 298123240210, 0, 453247177810, 0, 591218950450,
  0, 728121033010, 0, 0, 0, 279800547235, 0, 0, 0,
  591218950435, 0, 728121032995, 0, 0, 0, 0, 371925332500, 453247177300,
  0, 591218942740, 0, 728121025300, 0, 0, 0, 0, 0,
  453247181125, 0, 590149263685, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654885131350, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10042767921, 15729124641, 18632702513, 23245333281, 0, 31837070657, 36951183921,
  40393450817, 45507564081, 0, 0, 0, 18632702514, 23245333266, 0, 32369885490,
  36951184402, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  32369885475, 36951183891, 40926265635, 45507564051, 0, 0, 0, 0, 23245333268,
  28327948820, 32369877780, 36884328980, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 28327948581, 31837069637, 36884328741, 40393449797, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36409840726, 40930316886, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41391572327, 43774208391, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164419858, 0, 0,
  0, 2305270546, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271552276
]⟩

private def group22_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22308195418767, group22_pathWords59, 3, [1, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group22_pathWords59.checked 22308195418767 = true from checked_of_cells (cells := group22_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w1122, some w1, some w626, none, none, none, some w107, none, some w1802, none, none,
  none, some w625, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w635, none,
  none, none, none, none, none, none, none, none, none, some w233, none, some w214,
  none, none, none, none, none, none, none, none, some w5, some w1112, some w126, some w91,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w1533, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w3268, some w3385, some w2208, some w3148, none, some w5001, some w837,
  some w418, some w41, none, none, some w17, some w2246, some w3147, none, none, some w246, none, some w6176,
  none, none, none, none, none, none, some w297, some w1159, some w16, some w92, none, none,
  none, none, some w3527, some w4338, none, some w4597, none, none, none, none, none, none,
  none, some w3832, some w532, some w3668, some w4801, some w3174, none, none, none, none, none, none,
  some w96, some w471, some w181, some w523, none, none, none, none, none, none, none, some w2981,
  some w35, some w2992, none, none, none, none, none, none, none, none, some w3542, some w4829,
  none, none, none, none, none, none, none, none, none, some w29587, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372, some w612, some w6875, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17626, some w427, none, none, none, none, none, none, none, none,
  none, some w2530
]
private def group22_pathWords60 : PathTable 10 := ⟨#[
  0, 156071655985, 251665994785, 298123240225, 0, 0, 0, 591152960545, 0,
  702102787105, 0, 0, 0, 298123240210, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371925332260, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  453247177285, 0, 590149259845, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591215535190, 654885069910, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727548302200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754478385, 14908019745, 18632700705, 23245333281, 0, 31047701537, 36951184417,
  41397146657, 45507564577, 0, 0, 15729124674, 18632700690, 23245333266, 0, 0,
  36947060034, 0, 43881424194, 0, 0, 0, 0, 0, 0,
  32369885715, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23245304100,
  28327948580, 0, 36884328740, 0, 0, 0, 0, 0, 0,
  0, 28327481925, 31837065797, 36883862085, 40393445957, 45473796677, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36881834295, 41390589287, 45471768887, 0,
  0, 0, 0, 0, 0, 0, 0, 40353534840, 45471769464,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44880250217, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726, 2586911830, 2805015638, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2522096504,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883625
]⟩

private def group22_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22308195549719, group22_pathWords60, 3, [5, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group22_pathWords60.checked 22308195549719 = true from checked_of_cells (cells := group22_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w1122, some w1, some w626, none, none, none, some w147, none, some w11, none, none,
  none, some w625, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w635, some w3183,
  none, some w3084, none, none, none, none, none, none, none, some w233, none, some w214,
  none, none, none, none, none, none, none, none, some w5, some w4413, some w126, some w301,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w3571, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w17975, some w18064, some w18111, some w3148, some w4149, some w1297, some w4596,
  some w79, some w41, none, none, some w17, some w18110, some w3147, some w4571, none, some w4793, none, none,
  none, none, none, none, none, some w368, some w297, some w4159, some w16, some w19180, none, none,
  none, none, some w18230, some w4338, some w622, some w4597, some w4800, none, none, none, none, none,
  none, some w7332, some w532, some w7918, some w4801, none, none, none, none, none, none, none,
  some w96, some w471, some w1068, some w1377, none, none, none, none, none, none, none, some w115,
  some w35, some w6168, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2526, none, some w17759, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group22_pathWords61 : PathTable 10 := ⟨#[
  0, 156071655985, 251665994785, 298123240225, 0, 0, 0, 591218950705, 0,
  728121033265, 0, 0, 0, 298123240210, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371925332260, 436349841700,
  0, 589861368100, 0, 0, 0, 0, 0, 0, 0,
  453247177285, 0, 590149259845, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 589821983350, 654885069910, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386219640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9757424177, 15693599777, 18679833377, 23245333281, 27271865121, 32369885745, 36866335521,
  40926265905, 45507564577, 0, 0, 15729124674, 18679833362, 23245333266, 27271865106, 0,
  36866335506, 0, 0, 0, 0, 0, 0, 0, 27792851475,
  32369885715, 36349231635, 40926265875, 44939166227, 0, 0, 0, 0, 23999426852,
  28327948580, 31769375012, 36884328740, 40105554212, 0, 0, 0, 0, 0,
  0, 28327948869, 31837065797, 36884329029, 40393445957, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138727, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275615830, 0, 2735883670, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group22_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22312490385943, group22_pathWords61, 3, [5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group22_pathWords61.checked 22312490385943 = true from checked_of_cells (cells := group22_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, none, some w147, none, some w11, none, none,
  some w26, some w2, some w285, none, none, some w1028, none, some w50, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w8703, some w978, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, none, none, none, none, some w837,
  none, some w41, none, none, some w1740, none, none, none, none, some w1903, none, some w88,
  none, none, none, none, none, none, none, some w362, none, some w381, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w114,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4528, some w2654, none,
  none, none, none, some w1089, none, some w1181, none, none, some w5763, none, none, none,
  none, some w2587, none, some w2436, none, none, none, none, none, none, none, some w1223,
  none, some w4759, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group22_pathWords62 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 0, 591218950705, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 0, 591218950450,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 590460621910, 654885131350, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 0, 0, 0, 0, 36951184417,
  0, 45507564577, 0, 0, 15728006162, 0, 0, 0, 0,
  36951184402, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 36899734035, 0, 45489668627, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609647153, 980833313, 0, 0, 0, 0,
  2306233377, 0, 2843104289, 0, 0, 980833298, 0, 0, 0,
  0, 2306233362, 0, 2843104274, 0, 0, 0, 0, 0,
  0, 0, 2271560211, 0, 2808431123, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group22_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22316785353247, group22_pathWords62, 2, [0, 1, 2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group22_pathWords62.checked 22316785353247 = true from checked_of_cells (cells := group22_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group22_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w147, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, some w630, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w1907, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w4336, some w281, some w1707,
  some w4810, some w141, none, none, some w17, some w377, some w15, some w373, none, some w1706, none, some w142,
  none, none, none, none, none, none, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, some w2500, some w162, some w2507, none, none, none, none,
  none, some w638, some w21, some w4598, some w583, none, none, none, none, none, none, none,
  some w693, some w471, some w4364, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, none, none, some w4315, none, some w3134, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1476, none, some w5227,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group22_pathWords63 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 591218950705, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591218946340, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 590460560470, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27810550817, 32373953569, 36951184161,
  40930333729, 45507564321, 0, 0, 15729124674, 18630681362, 23211909906, 27793175874, 0,
  36951184146, 0, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 36899729700, 40926261540, 45489664292, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36903785029, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32651682902, 36409779286, 40704746582, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 0, 0,
  2306233121, 0, 2843104033, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271555876, 0, 2808426788, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group22_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22316785353495, group22_pathWords63, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group22_pathWords63.checked 22316785353495 = true from checked_of_cells (cells := group22_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch37 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group22_seed0, group22_seed1, group22_seed2, group22_seed3, group22_seed4, group22_seed5, group22_seed6, group22_seed7, group22_seed8, group22_seed9, group22_seed10, group22_seed11, group22_seed12, group22_seed13, group22_seed14, group22_seed15, group22_seed16, group22_seed17, group22_seed18, group22_seed19, group22_seed20, group22_seed21, group22_seed22, group22_seed23, group22_seed24, group22_seed25, group22_seed26, group22_seed27, group22_seed28, group22_seed29, group22_seed30, group22_seed31, group22_seed32, group22_seed33, group22_seed34, group22_seed35, group22_seed36, group22_seed37, group22_seed38, group22_seed39, group22_seed40, group22_seed41, group22_seed42, group22_seed43, group22_seed44, group22_seed45, group22_seed46, group22_seed47, group22_seed48, group22_seed49, group22_seed50, group22_seed51, group22_seed52, group22_seed53, group22_seed54, group22_seed55, group22_seed56, group22_seed57, group22_seed58, group22_seed59, group22_seed60, group22_seed61, group22_seed62, group22_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end
