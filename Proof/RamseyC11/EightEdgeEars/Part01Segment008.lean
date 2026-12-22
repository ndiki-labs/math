module
import Lean
import all RamseyC11.CliqueEarChecking

import all RamseyC11.EightEdgeEars.Part01Segment007


section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group52_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w100, some w143, none, some w32154, some w11, none, none,
  some w26, some w2, some w285, some w477, some w624, none, some w527, some w50, none, none, none, none,
  none, none, some w417, none, none, some w0, none, none, none, none, some w27, none,
  some w3708, none, some w3724, some w397, none, none, none, none, none, some w31, none, none,
  some w4205, none, none, none, none, none, none, none, some w34, none, some w4036, none,
  none, none, none, none, none, none, none, some w39, none, some w32916, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w483, some w281, none,
  some w1905, some w141, none, none, some w17, some w51, some w15, some w1035, some w851, none, some w124, some w142,
  none, none, none, none, none, some w755, some w248, none, some w16, some w93, none, none,
  none, none, some w201, some w82, some w2077, none, some w684, some w4824, none, none, none, none,
  none, some w239, some w86, none, some w282, some w8597, none, none, none, none, none, none,
  some w232, some w90, some w7406, some w29925, none, none, none, none, none, none, none, some w268,
  some w28466, some w1389, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12459, none, none,
  none, none, some w1615, some w2207, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6068, some w5787,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4127
]
private def group52_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690813985, 508218087985, 0, 662320939585,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 444690813970, 508216715650, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  508209758740, 0, 662320939540, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662251407205, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662318426230, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728034784615, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27181750833, 32373953569, 0,
  41395058721, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793174850, 32373953554,
  0, 40926265650, 45507564306, 0, 0, 0, 0, 0, 27180304803,
  31763630499, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 31763109924, 0, 40926261780, 43845648916, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 41390606181, 43776116581, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41390712950, 45502174038, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40840017255, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1094018946, 0, 0,
  0, 0, 2557891346, 2844222770, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891348, 2740353060, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2740195977
]⟩

private def group52_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563167519, group52_pathWords0, 3, [1, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group52_pathWords0.checked 17901563167519 = true from checked_of_cells (cells := group52_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w627, none, some w485, some w13, none, none,
  some w26, some w2, some w824, some w477, some w624, none, some w527, some w12, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  some w3708, none, some w3724, some w397, none, none, none, none, none, some w31, none, none,
  some w5086, none, none, none, none, none, none, none, some w34, none, some w4036, none,
  none, none, none, none, none, none, none, some w39, none, some w32897, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w2668, some w4341, none,
  some w80, some w141, none, none, none, some w51, some w15, some w1845, some w851, none, some w85, some w142,
  none, none, none, none, none, some w755, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, none, none, some w684, some w4824, none, none, none, none,
  none, some w239, some w86, none, some w282, some w8609, none, none, none, none, none, none,
  some w232, some w90, some w11521, some w29913, none, none, none, none, none, none, none, some w268,
  some w28458, some w1389, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7763,
  none, none, none, none, some w772, some w3963, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6068, some w3139,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4127
]
private def group52_pathWords1 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 508219267105, 0, 662303045665,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 444690813970, 508216715650, 0,
  662251595650, 728121033490, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508209758740, 0, 662320939540, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662298593125, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662318426230, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728031835495, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27182929953, 31763109921, 0,
  40926266145, 45507564321, 0, 0, 0, 18630613554, 23211909906, 27793175570, 32373953554,
  0, 40926266130, 45507564306, 0, 0, 0, 0, 0, 27180304803,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 40926261780, 43845648916, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 41390606181, 43823302501, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41393662070, 45501989718, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40837068135, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1129740321, 0, 0, 0,
  0, 2557891361, 2740353057, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891348, 2844222772, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2740195977
]⟩

private def group52_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563167535, group52_pathWords1, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group52_pathWords1.checked 17901563167535 = true from checked_of_cells (cells := group52_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, none, none, none,
  some w26, some w2, none, some w477, some w624, none, some w527, some w50, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, some w344,
  some w3708, none, some w3724, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w4036, none,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w130, some w139, some w14, some w2252, some w4341, none,
  some w1905, some w141, none, none, some w436, some w51, some w15, some w3658, some w851, none, some w124, some w142,
  none, none, none, some w4985, none, some w755, some w2255, none, some w123, some w93, none, none,
  none, none, some w201, some w82, some w895, none, some w684, some w4824, none, none, none, none,
  none, some w400, some w86, none, some w282, none, none, none, none, none, none, none,
  some w479, some w90, some w15336, some w1055, none, none, none, none, none, none, none, some w662,
  some w113, some w2605, none, none, none, none, none, none, none, none, some w711, some w114,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12459, none, none,
  none, none, some w1615, some w1641, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6068, some w25678,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4127
]
private def group52_pathWords2 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 444690813970, 508216715650, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  508209758740, 0, 662320939540, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662318426230, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 15729124673, 18630613553, 23211909921, 27793175873, 31763109921, 0,
  41395058721, 45507564321, 0, 0, 15729124626, 18630613554, 23211909906, 27793175826, 32373953554,
  0, 40926265650, 45507564306, 0, 0, 0, 17538976163, 0, 27180304803,
  31760484771, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373940564, 0, 40926261780, 43845648916, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 41394710646, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 45502109031, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1094018946, 0, 0,
  0, 0, 2557891346, 2844222738, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891348, 2843882772, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2740195977
]⟩

private def group52_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563167567, group52_pathWords2, 3, [1, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group52_pathWords2.checked 17901563167567 = true from checked_of_cells (cells := group52_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, some w443, none, none, none,
  some w26, some w2, none, some w477, some w624, none, some w527, some w50, none, none, none, some w476,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, some w3079,
  some w3708, none, some w3724, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w4036, none,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w1972, some w4341, none,
  some w1905, some w141, none, none, none, some w51, some w15, some w1224, some w851, none, some w124, some w142,
  none, none, none, none, none, some w755, none, none, some w123, some w176, none, none,
  none, none, some w201, some w82, some w8524, none, some w684, some w920, none, none, none, none,
  none, some w146, some w86, none, some w282, none, none, none, none, none, none, none,
  some w159, some w90, none, some w1055, none, none, none, none, none, none, none, some w200,
  some w113, some w1389, none, none, none, none, none, none, none, none, some w234, some w114,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12459, none, some w312,
  some w14577, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w23887, some w1685, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1865
]
private def group52_pathWords3 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 444690813970, 508216715650, 0,
  662251595650, 728121033010, 0, 0, 0, 279800416675, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690813460,
  508209758740, 0, 662320939540, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662318426230, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27793175841, 31763109921, 0,
  41395058721, 45507564321, 0, 0, 0, 18630613554, 23211909906, 27180378498, 32373953554,
  0, 40926265650, 45507564306, 0, 0, 0, 0, 0, 27180304803,
  0, 0, 40926265635, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 32373953044, 0, 40926261780, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 0, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41391572327, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1094018946, 0, 1737073426,
  1985194370, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1736594196, 2023371284, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371350
]⟩

private def group52_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563167631, group52_pathWords3, 3, [1, 3, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group52_pathWords3.checked 17901563167631 = true from checked_of_cells (cells := group52_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w143, none, some w443, some w11, none, none,
  some w26, some w2, some w730, none, some w1117, none, some w527, some w50, none, none, none, none,
  some w1252, none, some w417, none, none, some w0, none, none, none, none, some w27, none,
  some w401, none, some w62, none, none, none, none, none, none, some w31, some w4405, none,
  some w3005, some w1177, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w3569, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w483, none, some w2123,
  some w79, some w41, none, none, some w14894, some w1540, some w15, some w1035, none, some w1693, some w124, some w88,
  none, none, none, some w2534, some w26439, some w755, some w27150, none, some w16, some w93, none, none,
  none, none, some w201, some w82, some w5815, some w1109, some w4816, some w1506, none, none, none, none,
  none, some w239, some w86, some w15228, some w1709, some w5290, none, none, none, none, none, none,
  some w18500, some w90, some w7406, some w1055, none, none, none, none, none, none, none, some w15229,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w5282, some w114,
  none, none, none, none, none, none, none, none, none, some w4011, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w24806, some w5229, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2486
]
private def group52_pathWords4 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 508218087985, 0, 662272697665,
  728121033265, 0, 0, 251665994770, 298089816850, 361154255410, 0, 517983003970, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 361337686435, 0, 508216641955,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 507136016965, 0, 662272696645, 728120767045, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662253683335, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27181750833, 0, 36946724193,
  40926265905, 45507564577, 0, 0, 15729123650, 17556871730, 23211909906, 27793174850, 0,
  36946666818, 40926265650, 45507564562, 0, 0, 0, 18623924643, 23106587043, 27180304803,
  31696521635, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 31696001060, 36946712148, 41392043540, 45507547940, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946723173, 40925999685, 43797406021, 0, 0, 0,
  0, 0, 0, 32373941270, 36946711638, 41390712950, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946723175, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41390855208, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43778392713, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586984807, 2843881831,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736875401
]⟩

private def group52_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563168287, group52_pathWords4, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group52_pathWords4.checked 17901563168287 = true from checked_of_cells (cells := group52_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w627, none, some w485, some w13, none, none,
  some w26, some w2, some w824, none, some w3562, none, some w527, some w12, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  some w401, none, some w62, none, none, none, none, none, none, some w31, some w19531, none,
  some w3005, some w3332, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w19807, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w15, none, some w27151, none, some w85, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w86, none, some w4806, some w5290, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w113, some w29922, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w29293, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, none,
  some w6399, none, some w398, some w2963, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2204, none, some w8429, some w4130, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w24646, some w5229, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2486
]
private def group52_pathWords5 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 508219267105, 0, 662303045665,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 0, 517983196690, 0,
  662251595650, 728121033490, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 507117151045, 0, 662272696645, 728120763205, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662303019655, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 23211909906, 0, 31696595330,
  0, 40926266130, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373940549, 0, 40925995845, 43797406021, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41391572327, 45502120295, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43827729033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 0,
  2023371794, 0, 2557891602, 2844221746, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371077, 0, 2557875013, 2843881797, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552447335, 2843881831,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736875401
]⟩

private def group52_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563168303, group52_pathWords5, 2, [1, 4, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group52_pathWords5.checked 17901563168303 = true from checked_of_cells (cells := group52_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, none, none, none,
  some w26, some w2, some w730, none, some w624, none, some w527, some w50, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, some w344,
  some w401, none, some w3006, none, none, none, none, none, none, some w31, none, none,
  some w3005, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w130, some w139, some w14, none, none, none,
  some w8586, some w1204, none, none, some w436, some w1540, some w15, some w1224, some w6913, none, some w124, some w88,
  none, none, none, some w2534, some w5242, some w755, some w2255, none, some w123, some w93, none, none,
  none, none, some w201, some w82, some w895, some w1109, some w4816, some w4822, none, none, none, none,
  none, some w400, some w86, none, some w9356, some w5290, none, none, none, none, none, none,
  some w479, some w90, none, some w1055, none, none, none, none, none, none, none, some w662,
  some w113, some w2605, none, none, none, none, none, none, none, none, some w711, some w114,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17249, some w829, none,
  none, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4535, none, none, none, some w6072, none,
  none, none, none, none, none, none, none, none, some w17712
]
private def group52_pathWords6 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 0, 508216715650, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  517983049300, 0, 662272697620, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662272696645, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 15729124673, 18630613553, 23211909921, 0, 0, 0,
  41392043601, 43797407041, 0, 0, 15729124626, 17556871730, 23211909906, 27180378498, 31760558466,
  0, 40926265650, 45507564562, 0, 0, 0, 18623924643, 22572140963, 27180304803,
  31760484771, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373940564, 36946712148, 41392043540, 43797406996, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 0, 41392043541, 43797406021, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 0, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 45502109031, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1158916482, 1450744370, 0,
  0, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450713876, 0, 0, 0, 2586973780, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2587002725
]⟩

private def group52_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563168335, group52_pathWords6, 3, [1, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group52_pathWords6.checked 17901563168335 = true from checked_of_cells (cells := group52_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, some w884, some w143, none, none, some w11, none, none,
  some w11632, some w2, none, some w661, some w1117, none, none, none, none, none, none, some w1026,
  some w1252, none, some w19533, none, none, some w0, none, none, none, none, some w7, some w344,
  some w3707, none, some w2920, some w667, none, none, none, none, none, some w4, some w4405, none,
  some w3723, some w1177, none, none, none, none, none, none, some w11700, none, some w3090, none,
  none, none, none, none, none, none, none, some w13386, some w3569, none, none, none,
  none, none, none, none, none, none, some w13426, none, none, none, none, none,
  none, none, none, none, none, some w13454, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w6886, some w139, some w14, some w483, some w1690, some w2123,
  some w79, some w41, none, none, some w436, some w51, some w15, none, some w1413, some w1693, some w4613, some w1132,
  none, none, none, some w2534, none, some w18251, some w2255, none, some w16, some w6967, none, none,
  none, none, some w73, some w22, some w5815, some w1109, some w1225, some w1131, none, none, none, none,
  none, some w400, some w21, none, some w9356, some w1676, none, none, none, none, none, none,
  some w479, some w13035, none, some w6172, none, none, none, none, none, none, none, some w662,
  some w15332, some w19279, none, none, none, none, none, none, none, none, some w5282, some w15395,
  none, none, none, none, none, none, none, none, none, some w4011, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4317, some w25129, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6866
]
private def group52_pathWords7 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 444690801745, 508218087985, 0, 0,
  728121033265, 0, 0, 251665978690, 298089816850, 0, 444690797890, 517983003970, 0,
  0, 0, 0, 0, 0, 283826948515, 361337686435, 0, 507162823075,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  508168935460, 0, 662252714020, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 507136016965, 0, 662253830725, 728120767045, 0, 0, 0, 0,
  0, 0, 517983061270, 0, 662252562550, 0, 0, 0, 0,
  0, 0, 0, 0, 591147585895, 662253683335, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662268352120, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700688983945,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 15728788833, 18630613553, 23211909921, 27181750833, 32373941329, 36946724193,
  40926265905, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 0, 32373937474,
  36946666818, 41390794626, 45507563826, 0, 0, 0, 18623924643, 0, 26126485923,
  31760484771, 0, 40926265875, 45502191123, 0, 0, 0, 0, 23211909924,
  27793174820, 31696001060, 36946712148, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 0, 41392043541, 45507547717, 0, 0, 0,
  0, 0, 0, 32373940566, 36946724118, 0, 43777271926, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391772007, 45502189927, 0,
  0, 0, 0, 0, 0, 0, 0, 41390855208, 43793061496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43778392713, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557874757, 2737337877, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736079497
]⟩

private def group52_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563168343, group52_pathWords7, 3, [4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group52_pathWords7.checked 17901563168343 = true from checked_of_cells (cells := group52_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, some w443, none, none, none,
  some w26, some w2, some w730, some w600, some w624, none, some w527, some w50, none, none, none, some w5055,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, some w109,
  some w4846, none, some w15686, some w580, none, none, none, none, none, some w31, none, none,
  some w3005, none, none, none, none, none, none, none, some w6993, none, some w5353, none,
  none, none, none, none, none, none, none, some w7001, none, some w604, none, none,
  none, none, none, none, none, none, some w7009, none, none, none, none, none,
  none, none, none, none, none, some w7016, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, none, some w2598, none,
  none, some w1037, none, none, none, some w1540, some w15, some w1224, some w1270, none, some w124, some w88,
  none, none, none, some w2534, some w7854, some w755, none, none, some w123, some w176, none, none,
  none, none, some w201, some w82, some w352, some w8553, some w1116, some w920, none, none, none, none,
  none, some w146, some w15071, none, some w15327, some w4387, none, none, none, none, none, none,
  some w159, some w6931, none, some w1055, none, none, none, none, none, none, none, some w200,
  some w6945, some w19280, none, none, none, none, none, none, none, none, some w234, some w6960,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w3132, some w25683,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w5785
]
private def group52_pathWords8 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 444690797650, 508216715650, 0,
  662251595650, 728121033010, 0, 0, 0, 296913176995, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  508190892820, 0, 662253830740, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662272696645, 0, 0, 0, 0, 0,
  0, 0, 517983065110, 0, 662251579510, 0, 0, 0, 0,
  0, 0, 0, 0, 591147647335, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662269335160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700704712585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 0, 31761930801, 0,
  0, 45507564081, 0, 0, 0, 17556871730, 23211909906, 27180378498, 32373937234,
  0, 40926265650, 45507564562, 0, 0, 0, 18623924643, 22035270051, 27180304803,
  0, 0, 40926265635, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 32373936724, 36946728468, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 31696001061, 0, 41390864421, 45507547941, 0, 0, 0,
  0, 0, 0, 32373936726, 36946727958, 0, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41391833447, 45502251367, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43794044536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891092, 2843891220, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736018057
]⟩

private def group52_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563168399, group52_pathWords8, 3, [3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group52_pathWords8.checked 17901563168399 = true from checked_of_cells (cells := group52_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, none, some w143, none, none, some w11, none, none,
  none, some w2, none, none, some w1117, none, none, none, none, none, none, some w5055,
  some w1252, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w7463, none, some w15686, some w8761, none, none, none, none, none, some w4, some w4405, none,
  some w3723, some w1177, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w3569, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w483, some w2598, some w2123,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w9276, some w1693, none, none,
  none, none, none, some w2534, some w7854, none, some w248, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w5815, some w11444, some w5569, some w1506, none, none, none, none,
  none, some w146, some w15071, none, some w15327, some w4387, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, some w6515, none, none, none, none, none, none, none, none, some w5282, some w37,
  none, none, none, none, none, none, none, none, none, some w4011, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23466, some w1281,
  none, none, none, none, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w5764, none, none, none, none,
  none, some w25682, none, none, none, none, none, none, none, none, none, some w3383
]
private def group52_pathWords9 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 0, 508218087985, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  0, 0, 0, 0, 0, 296913176995, 361337686435, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517983003940, 0, 662253830740, 728120767060, 0, 0, 0, 0, 0,
  444690797125, 507136016965, 0, 662253830725, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662253683335, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27181750833, 31761930801, 36946724193,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373937746,
  36946666818, 0, 0, 0, 0, 0, 18623924643, 22035270051, 0,
  31763630499, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 31696001060, 36946666788, 41390864420, 45507547940, 0, 0, 0, 0,
  0, 27793174821, 31696001061, 0, 41390864421, 45507547941, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43778392711, 0,
  0, 0, 0, 0, 0, 0, 0, 41390855208, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43778392713, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983049569, 1164411441, 0, 0, 0,
  0, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164411411, 0,
  0, 0, 0, 0, 2843891219, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844221732
]⟩

private def group52_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563168407, group52_pathWords9, 3, [0, 2, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group52_pathWords9.checked 17901563168407 = true from checked_of_cells (cells := group52_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, none, none, none,
  some w26, some w2, some w730, some w477, some w624, none, some w19809, some w50, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  some w3708, none, some w3724, some w397, none, none, none, none, none, some w31, none, none,
  some w3005, none, none, none, none, none, none, none, some w34, none, some w4036, none,
  none, none, none, none, none, none, none, some w39, none, some w15765, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w2252, some w4341, none,
  some w1905, some w141, none, none, none, some w1540, some w15, some w1224, some w851, none, some w124, some w142,
  none, none, none, some w2534, some w5242, some w755, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, some w9277, some w1109, some w684, some w4824, none, none, none, none,
  none, some w239, some w11349, none, some w282, some w4186, none, none, none, none, none, none,
  some w7894, some w90, none, some w15478, none, none, none, none, none, none, none, some w10240,
  some w15280, some w1389, none, none, none, none, none, none, none, none, some w10296, some w114,
  none, none, none, none, none, none, none, none, none, some w6519, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23524, none, none,
  none, none, some w1615, some w2963, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6068, some w17789,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4127
]
private def group52_pathWords10 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 444690813970, 508216715650, 0,
  662318442370, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508209758740, 0, 662320939540, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662272696645, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662318426230, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728034001255, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27793175873, 31763109921, 0,
  41395058721, 45507564321, 0, 0, 0, 17556871730, 23211909906, 27180378498, 32373953554,
  0, 40926265650, 45507564306, 0, 0, 0, 18623924643, 22572140963, 27180304803,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373954068, 36946712148, 40926261780, 43845648916, 0, 0, 0, 0,
  0, 27793174853, 31694821941, 0, 41390606181, 45507547701, 0, 0, 0,
  0, 0, 0, 32373953558, 36946711638, 0, 45502125078, 0, 0,
  0, 0, 0, 0, 0, 36946919783, 40839233895, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 41394902648, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843151753, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1160865666, 0, 0,
  0, 0, 2557891346, 2844221746, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891348, 2737337876, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2740195977
]⟩

private def group52_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563168527, group52_pathWords10, 3, [1, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 34
  validPaths := (show group52_pathWords10.checked 17901563168527 = true from checked_of_cells (cells := group52_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, some w100, some w143, none, some w19811, some w11, none, none,
  none, some w2, none, none, some w1117, none, none, some w7025, none, none, none, none,
  some w1252, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w6994, none, some w62, some w67, none, none, none, none, none, some w4, some w4405, none,
  some w3723, some w1177, none, none, none, none, none, none, some w6556, none, none, none,
  none, none, none, none, none, none, none, some w7473, some w3569, some w19959, none, none,
  none, none, none, none, none, none, some w7496, none, none, none, none, none,
  none, none, none, none, none, some w7501, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w73, none, some w5815, none, some w162, some w1506, none, none, none, none,
  none, none, some w11349, none, some w1709, some w4186, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w10297, some w1389, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4011, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w23645, none, some w515, none, some w17715, some w3383,
  none, none, none, none, none, none, some w1139, none, some w11156, some w7302, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5496, some w14768, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17799
]
private def group52_pathWords11 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 444690813985, 508218087985, 0, 662318516065,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  0, 728120767810, 0, 0, 0, 0, 361337686435, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983265060, 0, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 507136016965, 0, 662253830725, 728120767045, 0, 0, 0, 0,
  0, 0, 517983257110, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591150719335, 662253683335, 728035045735, 0, 0,
  0, 0, 0, 0, 0, 0, 662318487160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701491144585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909924,
  0, 31696001060, 0, 40926261540, 45507547940, 0, 0, 0, 0,
  0, 0, 31694821941, 0, 40925999685, 45507547701, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41394905447, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43778392713, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1393981476, 0, 2023371044, 0, 2587189540, 2844221732, 0, 0, 0,
  0, 0, 0, 2023371333, 0, 2557874741, 2844221749, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552313191, 2740199783,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2740327049
]⟩

private def group52_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563168535, group52_pathWords11, 2, [3, 4, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group52_pathWords11.checked 17901563168535 = true from checked_of_cells (cells := group52_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w143, none, some w443, some w11, none, none,
  some w26, some w2, some w285, none, some w793, none, some w527, some w50, none, none, none, none,
  some w609, none, some w417, none, none, some w0, none, none, none, none, some w27, none,
  some w72, none, some w62, none, none, none, none, none, none, some w31, some w4638, none,
  some w4205, some w800, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w5354, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w7845, some w2803, some w14, some w483, none, some w1067,
  some w79, some w41, none, none, some w17, some w51, some w15, some w1035, none, some w1273, some w124, some w88,
  none, none, none, some w1173, some w319, some w755, some w248, none, some w16, some w7434, none, none,
  none, none, some w6101, some w82, some w5538, some w266, some w584, some w1451, none, none, none, none,
  none, some w6900, some w86, some w9312, some w1288, some w1359, none, none, none, none, none, none,
  some w7355, some w90, some w7406, some w1055, none, none, none, none, none, none, none, some w7926,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w5849, some w114,
  none, none, none, none, none, none, none, none, none, some w5287, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w24792, some w936, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group52_pathWords12 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 508218087985, 0, 662272697665,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 517982995810, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 361086028195, 0, 508216641955,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 507487334725, 0, 662251407205, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662251594375, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729123905, 18625370673, 23211909921, 27181750833, 0, 36946732353,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793174850, 0,
  36946658658, 40926265650, 45507564562, 0, 0, 0, 17488644515, 22588918179, 27180304803,
  31763630499, 0, 40926265875, 45507552275, 0, 0, 0, 0, 23128023828,
  27793175060, 31717958420, 36946650708, 41392043604, 45507552020, 0, 0, 0, 0,
  0, 26450997573, 32373940549, 36946657893, 40926064965, 45507551557, 0, 0, 0,
  0, 0, 0, 32373937190, 36946711638, 41390712950, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946657895, 41391572327, 45501990247, 0,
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
  0, 0, 0, 0, 0, 0, 0, 2586919527, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group52_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563169311, group52_pathWords12, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group52_pathWords12.checked 17901563169311 = true from checked_of_cells (cells := group52_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, some w443, none, none, none,
  some w26, some w2, some w698, none, some w793, none, some w527, some w50, none, none, none, some w1360,
  some w609, none, some w417, none, none, some w56, none, none, none, none, some w27, some w344,
  some w4026, none, some w3006, some w5382, none, none, none, none, none, some w31, some w4638, none,
  none, some w800, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w5354, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w6092, some w2803, some w14, none, some w8521, some w1067,
  some w8586, some w1204, none, none, some w436, some w51, some w15, some w1224, some w12945, some w1273, some w124, some w88,
  none, none, none, some w26115, some w2073, some w755, some w2255, none, some w123, some w5872, none, none,
  none, none, some w6101, some w82, some w5538, some w8554, some w11484, some w1451, none, none, none, none,
  none, some w400, some w9250, none, some w1288, some w2304, none, none, none, none, none, none,
  some w479, some w90, none, some w1055, none, none, none, none, none, none, none, some w662,
  some w113, some w2605, none, none, none, none, none, none, none, none, some w5849, some w114,
  none, none, none, none, none, none, none, none, none, some w5287, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w17292, none, some w17445, none,
  none, some w2115, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6851, none, none, some w6086, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w9183
]
private def group52_pathWords13 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 0,
  662251595650, 728121033010, 0, 0, 0, 296661518755, 361086028195, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  517983069460, 0, 662272697620, 728120832340, 0, 0, 0, 0, 0,
  444690800965, 507487334725, 0, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662251594375, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 15728796993, 18625370673, 23211909921, 0, 32373941841, 36946732353,
  41392043601, 43797407041, 0, 0, 15729124626, 18630613554, 23211909906, 27180378498, 32373937506,
  36946658658, 40926265650, 45507564562, 0, 0, 0, 17538648483, 21783611811, 27180304803,
  31760484771, 0, 40926265635, 45502321683, 0, 0, 0, 0, 23128023828,
  27793175060, 31717958420, 36946732308, 40926064980, 45507552020, 0, 0, 0, 0,
  0, 27793175061, 31717958421, 0, 40926064965, 45507552021, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 0, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 45502109031, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724648, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776303753, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1410501027,
  0, 2015777811, 0, 0, 2844221971, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371285, 0, 0, 2844221973, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843874663
]⟩

private def group52_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563169359, group52_pathWords13, 3, [2, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group52_pathWords13.checked 17901563169359 = true from checked_of_cells (cells := group52_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w884, some w143, none, none, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1360,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w344,
  some w2182, none, some w2920, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w1955, none, some w3090, none,
  none, none, none, none, none, none, none, some w1957, none, none, none, none,
  none, none, none, none, none, none, some w1958, none, none, none, none, none,
  none, none, none, none, none, some w1959, none, none, none, none, none, none,
  none, none, none, none, none, some w971, none, some w2803, some w14, some w483, some w1690, none,
  some w79, some w41, none, none, some w436, some w51, some w15, none, some w1413, none, some w4613, some w1132,
  none, none, none, none, some w2073, none, some w2255, none, some w16, some w1251, none, none,
  none, none, some w73, some w22, some w895, some w4163, some w1225, some w1131, none, none, none, none,
  none, some w400, some w9250, none, some w282, some w2304, none, none, none, none, none, none,
  some w479, some w3995, none, some w6172, none, none, none, none, none, none, none, some w662,
  some w4815, some w2605, none, none, none, none, none, none, none, none, some w711, some w4010,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, some w149, some w6846, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, some w515, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2326
]
private def group52_pathWords14 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690801745, 508218087985, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 296661518755, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  517983000100, 0, 662252714020, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982999590, 0, 662252562550, 0, 0, 0, 0,
  0, 0, 0, 0, 591146599015, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662252562040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700436342665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 0, 18625370673, 23211909921, 27181750833, 32373941329, 0,
  40926265905, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 0, 32373937474,
  0, 41390794626, 45507563826, 0, 0, 0, 0, 21783611811, 0,
  31760484771, 0, 40926265875, 45507563811, 0, 0, 0, 0, 23211909924,
  27793174820, 32373940564, 36946662948, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 31717958421, 0, 41390606181, 45507552021, 0, 0, 0,
  0, 0, 0, 32373940566, 36946662438, 0, 43777271926, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41390785127, 45502109031, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43777271416,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 1737073441, 1982372401,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371046
]⟩

private def group52_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563169367, group52_pathWords14, 3, [0, 3, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group52_pathWords14.checked 17901563169367 = true from checked_of_cells (cells := group52_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w65, some w3862, some w3, none, some w529, some w634, none, some w443, none, none, none,
  some w26, some w2, some w698, some w600, some w793, none, some w527, some w50, none, none, none, some w476,
  some w609, none, some w417, none, none, some w3890, none, none, none, none, some w27, some w109,
  some w4846, none, some w62, some w580, none, none, none, none, none, some w31, some w4638, none,
  none, some w800, none, none, none, none, none, none, some w4642, none, some w5353, none,
  none, none, none, none, none, none, none, some w5081, some w5354, some w604, none, none,
  none, none, none, none, none, none, some w5085, none, none, none, none, none,
  none, none, none, none, none, some w5091, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w2803, some w14, none, some w2598, some w1067,
  none, some w1037, none, none, none, some w51, some w15, some w1224, some w1270, some w1273, some w124, some w88,
  none, none, none, some w1173, none, some w755, none, none, some w4368, some w176, none, none,
  none, none, some w6101, some w82, some w5538, some w266, some w1116, some w920, none, none, none, none,
  none, some w146, some w86, none, some w1288, some w1359, none, none, none, none, none, none,
  some w159, some w5837, none, some w1055, none, none, none, none, none, none, none, some w200,
  some w7407, some w1144, none, none, none, none, none, none, none, none, some w5849, some w6513,
  none, none, none, none, none, none, none, none, none, some w5287, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w3263, some w25052, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w5785
]
private def group52_pathWords15 : PathTable 10 := ⟨#[
  0, 153168078145, 251665982785, 298089816865, 0, 444690801985, 517983069505, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 444690797650, 517982995810, 0,
  662251595650, 728121033010, 0, 0, 0, 279800416675, 361086028195, 0, 508216641955,
  0, 0, 728120841235, 0, 0, 0, 0, 371390558740, 444690797140,
  508190892820, 0, 662249698900, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 507487334725, 0, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517982995750, 0, 662251579510, 0, 0, 0, 0,
  0, 0, 0, 0, 591146537575, 662251594375, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662251579000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420614025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18625370673, 23211909921, 0, 31761930801, 36946732353,
  0, 45507564081, 0, 0, 0, 18630613554, 23211909906, 27180378498, 32373937234,
  36946658658, 40926265650, 45507564562, 0, 0, 0, 17488644515, 0, 27180304803,
  0, 0, 40926073875, 45507564051, 0, 0, 0, 0, 23128023828,
  27793175060, 31717958420, 36946650708, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 40926064965, 45507551557, 0, 0, 0,
  0, 0, 0, 32373936726, 36946658598, 0, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390723687, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724648, 43776288376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776303753, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586912103, 2736018023,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736018057
]⟩

private def group52_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563169423, group52_pathWords15, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 43
  validPaths := (show group52_pathWords15.checked 17901563169423 = true from checked_of_cells (cells := group52_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w2905, none, some w3, none, none, some w30872, none, some w443, some w3205, none, none,
  some w26, some w2, some w698, some w477, some w793, none, some w527, some w50, none, none, none, none,
  some w609, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  some w2909, none, some w3724, some w397, none, none, none, none, none, some w31, some w4638, none,
  none, some w800, none, none, none, none, none, none, some w2772, none, some w4036, none,
  none, none, none, none, none, none, none, some w2915, some w5354, some w604, none, none,
  none, none, none, none, none, none, some w2922, none, none, none, none, none,
  none, none, none, none, none, some w2925, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w851, none, some w124, some w142,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w4817, some w1389, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w5287, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w11115, none, some w1615, some w2207, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5496, some w12671, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4127
]
private def group52_pathWords16 : PathTable 10 := ⟨#[
  0, 165232129345, 0, 298089816865, 0, 0, 507487335745, 0, 662272697665,
  728120833345, 0, 0, 251665994770, 298089816850, 361107130210, 444690813970, 517982995810, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 361086028195, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983265300, 0, 662320939540, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 507487334725, 0, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983256870, 0, 662318426230, 0, 0, 0, 0,
  0, 0, 0, 0, 591150715495, 662251594375, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662318425720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701490161545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 32373953554,
  0, 40926265650, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41394901607, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776303753, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2023372130, 0, 2557891346, 2844222770, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552313191, 2740195943,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2740195977
]⟩

private def group52_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563169551, group52_pathWords16, 2, [1, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group52_pathWords16.checked 17901563169551 = true from checked_of_cells (cells := group52_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, some w443, none, none, none,
  some w26, some w2, some w730, none, some w793, none, some w527, some w50, none, none, none, none,
  some w609, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  some w401, none, some w62, none, none, none, none, none, none, some w31, some w4638, none,
  some w3005, some w800, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w5354, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6092, some w2803, some w14, none, none, some w1067,
  none, some w1204, none, none, none, some w1540, some w15, some w1224, none, some w1273, some w124, some w88,
  none, none, none, some w2534, some w26363, some w755, none, none, some w123, some w5872, none, none,
  none, none, some w6101, some w82, some w5538, some w1109, some w4816, some w1451, none, none, none, none,
  none, some w6900, some w86, some w9316, some w1288, some w1359, none, none, none, none, none, none,
  some w232, some w90, none, some w1055, none, none, none, none, none, none, none, some w268,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w5849, some w114,
  none, none, none, none, none, none, none, none, none, some w5287, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2204, none, some w4545, some w4130, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2112, some w5229, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2486
]
private def group52_pathWords17 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 0, 517982995810, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 361086028195, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 507487334725, 0, 662272696645, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662251594375, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15728796993, 18625370673, 23211909921, 0, 0, 36946732353,
  0, 43797407041, 0, 0, 0, 17556871730, 23211909906, 27180378498, 0,
  36946658658, 40926265650, 45507564562, 0, 0, 0, 18623924643, 22571813283, 27180304803,
  0, 0, 40926265635, 45502321683, 0, 0, 0, 0, 23128023828,
  27793175060, 31717958420, 36946712148, 41392043540, 45507552020, 0, 0, 0, 0,
  0, 26450997573, 32373940549, 36946731333, 40926064965, 45507551557, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724648, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776303753, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371077, 0, 2557878597, 2843881797, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552317287, 2843881831,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736875401
]⟩

private def group52_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563170319, group52_pathWords17, 3, [4, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 38
  validPaths := (show group52_pathWords17.checked 17901563170319 = true from checked_of_cells (cells := group52_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w143, none, none, some w11, none, none,
  none, some w2, none, none, some w1117, none, none, none, none, none, none, none,
  some w1252, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w401, none, some w62, none, none, none, none, none, none, some w4, some w3561, none,
  some w3723, some w1177, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w3569, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6886, some w2803, some w14, some w483, none, some w2123,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, some w1693, none, none,
  none, none, none, some w2534, some w319, none, some w248, none, some w16, some w6967, none, none,
  none, none, some w73, some w22, some w3985, some w1109, some w5569, some w1506, none, none, none, none,
  none, some w87, some w21, some w4794, some w1709, some w1676, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w6515, none, none, none, none, none, none, none, none, some w5282, some w37,
  none, none, none, none, none, none, none, none, none, some w4011, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2655, none,
  some w8382, none, none, none, none, some w1815, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w12481, none, none, none,
  none, some w2115, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1896
]
private def group52_pathWords18 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 508218087985, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  0, 0, 0, 0, 0, 0, 361337686435, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 517983003205, 0, 662253830725, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662253683335, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15728788833, 18625370673, 23211909921, 27181750833, 0, 36946724193,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36946666818, 0, 0, 0, 0, 0, 18623924643, 22588918179, 0,
  31763630499, 0, 40926265875, 45502191123, 0, 0, 0, 0, 23211909924,
  27793174820, 32373937700, 36946712148, 41390864420, 45507547940, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946666053, 40925999685, 45507547717, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43778392711, 0,
  0, 0, 0, 0, 0, 0, 0, 41390855208, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43778392713, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983070241, 0, 1411947057, 0, 0,
  0, 0, 2844222001, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1411937811,
  0, 0, 0, 0, 2844221971, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222021
]⟩

private def group52_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563170327, group52_pathWords18, 3, [0, 2, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group52_pathWords18.checked 17901563170327 = true from checked_of_cells (cells := group52_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w59, none, some w443, some w11, none, none,
  some w26, some w2, some w285, none, some w422, none, some w527, some w50, none, none, none, none,
  none, none, some w417, none, none, some w0, none, none, none, none, some w27, none,
  none, none, some w62, none, none, none, none, none, none, some w31, some w3304, none,
  some w3199, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w4206, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w15, none, some w254, none, some w124, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w86, none, some w564, some w5584, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w113, some w29926, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3856, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, none,
  some w5490, none, some w5784, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2204, none, some w5498, some w4130, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w24650, some w2873, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2328
]
private def group52_pathWords19 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 517983327265, 0, 662272697665,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 517983327250, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 507789189445, 0, 662338806085, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662336443015, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 23211909906, 0, 32373957954,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373940549, 0, 40926126405, 43863515461, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41391572327, 45502174055, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861152393, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 0,
  2023371074, 0, 2587251730, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371077, 0, 2557882693, 2843881797, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552501095, 2843874151,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2741322377
]⟩

private def group52_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563171359, group52_pathWords19, 2, [1, 4, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group52_pathWords19.checked 17901563171359 = true from checked_of_cells (cells := group52_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w627, none, some w485, some w13, none, none,
  some w26, some w2, some w824, none, some w422, none, some w527, some w12, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  none, none, some w62, none, none, none, none, none, none, some w31, some w3304, none,
  some w3199, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w4206, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w15, none, some w1619, none, some w85, some w8643,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w86, none, some w564, some w5584, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w113, some w29914, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3856, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, none,
  some w6399, none, some w14697, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2204, none, some w5498, some w4130, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w24642, some w2873, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group52_pathWords20 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 508219267105, 0, 662303045665,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 0, 517983327250, 0,
  662251595650, 728121033490, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 507789189445, 0, 662338806085, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662336443015, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 23211909906, 0, 31763704194,
  0, 40926266130, 45507556370, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373940549, 0, 40926126405, 43863515461, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41391572327, 45501989735, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861152393, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 0,
  2023371794, 0, 2557883410, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371077, 0, 2557882693, 2843881797, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552316775, 2843874151,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group52_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563171375, group52_pathWords20, 2, [1, 4, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group52_pathWords20.checked 17901563171375 = true from checked_of_cells (cells := group52_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, none, none, none,
  some w26, some w2, none, none, some w422, none, some w527, some w50, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, some w344,
  some w15572, none, some w3006, some w7026, none, none, none, none, none, some w31, some w3304, none,
  some w3199, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w4206, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w5244, none, some w4340, none, some w4375, some w546, none, none, none, none,
  none, none, some w12900, none, some w13137, some w2766, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w113, some w2605, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3856, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4535, none, some w1685, none, some w8431, some w17805,
  none, none, none, none, none, none, some w6851, none, some w11157, some w25190, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w6071, some w2873, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17804
]
private def group52_pathWords21 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 517983327250, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  507789189460, 0, 662272697620, 728120893780, 0, 0, 0, 0, 0,
  444690800965, 507789189445, 0, 662338806085, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662336443015, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23146889748,
  0, 31736824340, 0, 41396175380, 45507555860, 0, 0, 0, 0,
  0, 0, 31736824341, 0, 41396175381, 45507555861, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41391572327, 45502109031, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861152393, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450713876, 0, 2023371284, 0, 2557882900, 2741469716, 0, 0, 0,
  0, 0, 0, 2023371285, 0, 2557882901, 2741469717, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586973543, 2843874151,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2741310089
]⟩

private def group52_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563171407, group52_pathWords21, 2, [3, 4, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group52_pathWords21.checked 17901563171407 = true from checked_of_cells (cells := group52_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, some w59, none, some w32166, some w11, none, none,
  none, some w2, none, some w661, none, none, none, some w2929, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w344,
  some w2910, none, some w2920, some w667, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, some w3090, none,
  none, none, none, none, none, none, none, some w6, none, some w32917, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w971, none, some w1519, some w14, some w483, some w1690, some w188,
  some w79, some w41, none, none, some w436, some w51, some w15, none, some w3836, none, some w7943, some w1132,
  none, none, none, none, none, none, some w2255, none, some w16, some w1251, none, none,
  none, none, some w73, some w22, some w895, some w6933, some w1225, some w165, none, none, none, none,
  none, some w400, some w12900, none, some w13137, some w2766, none, none, none, none, none, none,
  some w479, some w23, none, some w29927, none, none, none, none, none, none, none, some w662,
  some w28467, some w2605, none, none, none, none, none, none, none, none, some w711, some w37,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, none, none, none, some w2017, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1442, some w1051,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17804
]
private def group52_pathWords22 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 517983327265, 0, 662338806865,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 728120890690, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  517983326500, 0, 662252714020, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662252562550, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728035038055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 0, 18626549793, 23211909921, 27181750833, 32373941329, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 0, 32373957906,
  0, 40926123330, 45507563826, 0, 0, 0, 0, 0, 0,
  31760484771, 0, 40926265875, 45507563811, 0, 0, 0, 0, 23211909924,
  27793174820, 32373940564, 36946989348, 40926253860, 45507555620, 0, 0, 0, 0,
  0, 27793175061, 31736824341, 0, 41396175381, 45507555861, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 0, 45502189878, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 40840270695, 45502109031, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 0, 0,
  0, 2587251745, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557882660, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2741310089
]⟩

private def group52_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563171415, group52_pathWords22, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group52_pathWords22.checked 17901563171415 = true from checked_of_cells (cells := group52_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, some w30878, none, some w32167, some w3333, none, none,
  some w26, some w2, none, some w600, some w422, none, some w527, some w50, none, none, none, some w476,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, some w109,
  some w2692, none, some w62, some w580, none, none, none, none, none, some w31, some w3304, none,
  some w3199, some w374, none, none, none, none, none, none, some w34, none, some w5353, none,
  none, none, none, none, none, none, none, some w39, some w4206, some w32919, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w1519, some w14, some w26632, some w1673, none,
  some w6150, some w1037, none, none, none, some w51, some w15, some w1224, some w1270, some w607, some w124, some w88,
  none, none, none, none, none, some w755, none, none, some w123, some w176, none, none,
  none, none, some w5244, some w82, some w4340, some w3996, some w4375, some w546, none, none, none, none,
  none, some w146, some w86, none, some w564, some w897, none, none, none, none, none, none,
  some w159, some w90, none, some w29929, none, none, none, none, none, none, none, some w200,
  some w28469, some w1144, none, none, none, none, none, none, none, none, some w4374, some w114,
  none, none, none, none, none, none, none, none, none, some w3856, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w3263, some w2873, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w5785
]
private def group52_pathWords23 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 507789190465, 0, 662338807105,
  728120894785, 0, 0, 251665994770, 298089816850, 0, 444690797650, 517983327250, 0,
  662251595650, 728121033010, 0, 0, 0, 279800416675, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  517983326740, 0, 662249698900, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 507789189445, 0, 662338806085, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662251579510, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662336443015, 728036021095, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18626549793, 23211909921, 26752853313, 32373957921, 0,
  40926127425, 45507564081, 0, 0, 0, 18630613554, 23211909906, 27180378498, 32373937234,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 0, 0, 27180304803,
  0, 0, 40926265635, 45507564051, 0, 0, 0, 0, 23146889748,
  27793175060, 31736824340, 36946989588, 41396175380, 45507555860, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 40926126405, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 0, 45502251318, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40841253735, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41396027688, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861152393, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586912103, 2843874151,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736018057
]⟩

private def group52_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563171471, group52_pathWords23, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group52_pathWords23.checked 17901563171471 = true from checked_of_cells (cells := group52_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, none, none, none,
  some w26, some w2, none, some w477, some w422, none, some w527, some w2472, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  some w3708, none, some w3724, some w397, none, none, none, none, none, some w31, some w3304, none,
  some w3199, some w374, none, none, none, none, none, none, some w34, none, some w4036, none,
  none, none, none, none, none, none, none, some w39, some w4206, some w32899, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4134, some w130, some w1519, some w14, some w2252, some w4341, none,
  some w1905, some w141, none, none, none, some w51, some w15, some w1224, some w851, some w607, some w3410, some w142,
  none, none, none, none, none, some w755, none, none, some w123, some w93, none, none,
  none, none, some w5244, some w82, some w4340, none, some w684, some w546, none, none, none, none,
  none, some w6107, some w86, none, some w564, some w5584, none, none, none, none, none, none,
  some w232, some w90, none, some w29915, none, none, none, none, none, none, none, some w268,
  some w28459, some w1389, none, none, none, none, none, none, none, none, some w4374, some w114,
  none, none, none, none, none, none, none, none, none, some w3856, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5496, some w2873, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4127
]
private def group52_pathWords24 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 444690813970, 517983327250, 0,
  662251595650, 728120906770, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508209758740, 0, 662320939540, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 507789189445, 0, 662338806085, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662318426230, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662336443015, 728031843175, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10899121473, 15729124673, 18626549793, 23211909921, 27793175873, 31763109921, 0,
  41395058721, 45507564321, 0, 0, 0, 18630613554, 23211909906, 27180378498, 32373953554,
  36946990098, 40926139410, 45507564306, 0, 0, 0, 0, 0, 27180304803,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23146889748,
  27793175060, 31736824340, 0, 40926261780, 45507555860, 0, 0, 0, 0,
  0, 26752852293, 32373940549, 0, 40926126405, 43863515461, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 45501990198, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40837075815, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 41396027688, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861152393, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552313191, 2843874151,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2740195977
]⟩

private def group52_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563171599, group52_pathWords24, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group52_pathWords24.checked 17901563171599 = true from checked_of_cells (cells := group52_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, none, none, none,
  some w26, some w2, some w730, none, some w422, none, some w527, some w50, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  some w401, none, some w62, none, none, none, none, none, none, some w31, some w3304, none,
  some w3199, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w4206, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4134, some w130, some w1519, some w14, none, some w1503, none,
  none, some w5594, none, none, none, some w1540, some w15, some w1224, none, some w607, some w124, some w88,
  none, none, none, some w2534, some w5242, some w755, none, none, some w123, some w93, none, none,
  none, none, some w5244, some w82, some w4340, some w1109, some w4375, some w546, none, none, none, none,
  none, some w6107, some w86, none, some w564, some w5584, none, none, none, none, none, none,
  some w232, some w90, none, some w1055, none, none, none, none, none, none, none, some w268,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w4374, some w114,
  none, none, none, none, none, none, none, none, none, some w3856, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2204, none, some w5498, some w4130, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2112, some w5229, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2486
]
private def group52_pathWords25 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 0, 517983327250, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 507789189445, 0, 662338806085, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662336443015, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10899121473, 15729124673, 18626549793, 23211909921, 0, 32373957953, 0,
  0, 45502129473, 0, 0, 0, 17556871730, 23211909906, 27180378498, 0,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 18623924643, 22572140963, 27180304803,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23146889748,
  27793175060, 31736824340, 36946712148, 41396175380, 45507555860, 0, 0, 0, 0,
  0, 26752852293, 32373940549, 0, 40926126405, 43863515461, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41396027688, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861152393, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371077, 0, 2557882693, 2843881797, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552317287, 2843881831,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736875401
]⟩

private def group52_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563172367, group52_pathWords25, 3, [4, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group52_pathWords25.checked 17901563172367 = true from checked_of_cells (cells := group52_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, none, some w59, none, none, some w11, none, none,
  none, some w2, none, none, some w1117, none, none, none, none, none, none, none,
  some w1252, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w401, none, some w62, none, none, none, none, none, none, some w4, some w15608, none,
  some w3723, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w3569, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6886, some w1519, some w14, some w483, none, some w188,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w254, some w1693, none, none,
  none, none, none, some w2534, none, none, some w248, none, some w16, some w6967, none, none,
  none, none, some w73, some w22, some w15121, some w1109, some w5569, some w165, none, none, none, none,
  none, some w87, some w21, some w18739, some w160, some w1676, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w6515, none, none, none, none, none, none, none, none, some w5282, some w37,
  none, none, none, none, none, none, none, none, none, some w4011, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w5483, none, some w515, none, some w1442, none,
  none, none, none, none, none, none, some w1139, none, some w24837, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group52_pathWords26 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 0, 517983327265, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  0, 0, 0, 0, 0, 0, 361337686435, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 517983310405, 0, 662253830725, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662253683335, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15728788833, 18626549793, 23211909921, 27181750833, 0, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  36946666818, 0, 0, 0, 0, 0, 18623924643, 0, 0,
  31763630499, 0, 40926265875, 45502191123, 0, 0, 0, 0, 23211909924,
  27793174820, 32373956900, 36946712148, 41390864420, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946973253, 40926122565, 45507547717, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43778392711, 0,
  0, 0, 0, 0, 0, 0, 0, 41390855208, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43778392713, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1446680612, 0, 2023371044, 0, 2557882660, 0, 0, 0, 0,
  0, 0, 0, 2023371333, 0, 2587234885, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group52_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563172375, group52_pathWords26, 3, [3, 4, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group52_pathWords26.checked 17901563172375 = true from checked_of_cells (cells := group52_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, some w443, none, none, none,
  some w26, some w2, some w698, none, some w422, none, some w527, some w50, none, none, none, none,
  some w609, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  some w72, none, some w62, none, none, none, none, none, none, some w31, some w2835, none,
  some w3199, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w4206, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4134, some w6092, some w1519, some w14, none, some w1503, some w1067,
  none, some w5594, none, none, none, some w51, some w15, some w1224, none, some w607, some w124, some w88,
  none, none, none, some w1173, none, some w755, none, none, some w123, some w5872, none, none,
  none, none, some w5244, some w82, some w3401, some w266, some w4375, some w546, none, none, none, none,
  none, some w6107, some w86, some w3540, some w564, some w1359, none, none, none, none, none, none,
  some w232, some w90, none, some w1055, none, none, none, none, none, none, none, some w268,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w4374, some w114,
  none, none, none, none, none, none, none, none, none, some w3856, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w24083, none, some w14715, some w4130, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2112, some w2873, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group52_pathWords27 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517983327250, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 361086028195, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 517983314245, 0, 662338806085, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662336443015, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10899121473, 15728796993, 18626549793, 23211909921, 0, 32373957953, 36946732353,
  0, 45502129473, 0, 0, 0, 18630613554, 23211909906, 27180378498, 0,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 17488644515, 0, 27180304803,
  0, 0, 40926265635, 45502321683, 0, 0, 0, 0, 23146889748,
  27793175060, 32373957140, 36946650708, 41396175380, 45507555860, 0, 0, 0, 0,
  0, 26752852293, 32373940549, 36946977093, 40926126405, 45507551557, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41396027688, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861152393, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2015768901, 0, 2587238725, 2843881797, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552317287, 2843874151,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group52_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563173391, group52_pathWords27, 3, [4, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 44
  validPaths := (show group52_pathWords27.checked 17901563173391 = true from checked_of_cells (cells := group52_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w143, none, some w443, some w11, none, none,
  some w26, some w2, some w136, none, some w624, none, some w527, some w50, none, none, none, none,
  none, none, some w417, none, none, some w0, none, none, none, none, some w27, none,
  none, none, some w62, none, none, none, none, none, none, some w31, some w833, none,
  some w1101, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w483, some w3978, none,
  some w79, some w41, none, none, some w1478, some w359, some w15, some w1035, some w15073, none, some w124, some w88,
  none, none, none, none, some w12818, some w755, some w12901, none, some w16, some w445, none, none,
  none, none, some w201, some w82, none, none, some w584, some w326, none, none, none, none,
  none, some w239, some w86, some w2339, some w2547, some w2126, none, none, none, none, none, none,
  some w1420, some w90, some w7406, some w1055, none, none, none, none, none, none, none, some w1645,
  some w113, some w10355, none, none, none, none, none, none, none, none, some w1768, some w114,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3257, some w829, none,
  none, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4535, none, none, none, some w14713, none,
  none, none, none, none, none, none, none, none, some w7280
]
private def group52_pathWords28 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 508218087985, 0, 662272697665,
  728121033265, 0, 0, 251665994770, 298089816850, 362514326290, 0, 508216715650, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 0, 662249698885, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27181750833, 31745153585, 0,
  40926265905, 45507564577, 0, 0, 15729124370, 18916942610, 23211909906, 27793174850, 31743781250,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 23153772963, 27180304803,
  31743707555, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946711653, 41392043589, 43774408261, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711638, 41390712950, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 41391572327, 45502108775, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572600, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1182308914, 1450744370, 0,
  0, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450713876, 0, 0, 0, 2587002724, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2586973285
]⟩

private def group52_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563175455, group52_pathWords28, 3, [1, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group52_pathWords28.checked 17901563175455 = true from checked_of_cells (cells := group52_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w137, none, some w627, none, some w485, some w13, none, none,
  some w26, some w2, some w136, none, some w624, none, some w527, some w12, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  none, none, some w62, none, none, none, none, none, none, some w31, some w833, none,
  some w1101, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2876, none, some w340, some w14, none, none, none,
  some w80, none, none, none, none, some w359, some w15, none, none, none, some w85, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w201, none, none, none, some w584, none, none, none, none, none,
  none, none, none, none, some w2547, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12445, none, some w1281,
  some w9977, none, none, none, some w4122, none, none, none, none, some w3257, some w829, none,
  none, none, some w8432, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4535, none, none, none, some w14713, none,
  none, none, none, none, none, none, none, none, some w7280
]
private def group52_pathWords29 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 362514326305, 0, 508219267105, 0, 662303045665,
  728121033505, 0, 0, 251665994770, 298089816850, 362514326290, 0, 508216715650, 0,
  662251595650, 728121033490, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 0, 662249698885, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004865, 0, 18916942625, 23211909921, 0, 0, 0,
  40926266145, 0, 0, 0, 0, 18916942610, 23211909906, 0, 0,
  0, 40926266130, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909908,
  0, 0, 0, 41392043604, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 41392043589, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 678843441, 0, 1164411441, 1413126177, 0, 0,
  0, 2557887265, 0, 0, 0, 0, 1182308914, 1450744370, 0,
  0, 0, 2557887250, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450713876, 0, 0, 0, 2587002724, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2586973285
]⟩

private def group52_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563175471, group52_pathWords29, 2, [0, 1, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group52_pathWords29.checked 17901563175471 = true from checked_of_cells (cells := group52_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w137, none, none, none, some w443, none, none, none,
  some w26, some w2, some w136, none, some w624, none, some w19790, some w50, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, some w344,
  some w5072, none, some w3006, none, none, none, none, none, none, some w31, some w833, none,
  some w32131, none, none, none, none, none, none, none, some w4200, none, none, none,
  none, none, none, none, none, none, none, some w4648, none, some w19955, none, none,
  none, none, none, none, none, none, some w4653, none, none, none, none, none,
  none, none, none, none, none, some w4657, none, none, none, none, none, none,
  none, none, none, none, none, some w2876, some w130, some w340, some w14, none, none, none,
  some w9357, some w1204, none, none, some w1478, some w359, some w15, some w1224, some w15073, none, some w124, some w88,
  none, none, none, some w26225, some w12818, some w755, some w12901, none, some w123, some w93, none, none,
  none, none, some w201, some w82, some w895, some w11445, some w584, some w4822, none, none, none, none,
  none, some w400, some w86, some w2339, some w2547, some w29257, none, none, none, none, none, none,
  some w1420, some w9314, none, some w29919, none, none, none, none, none, none, none, some w1645,
  some w8583, some w10355, none, none, none, none, none, none, none, none, some w1768, some w9380,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3257, some w829, none,
  none, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4535, none, none, none, some w17705, none,
  none, none, none, none, none, none, none, none, some w7280
]
private def group52_pathWords30 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 362514326305, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 0, 508216715650, 0,
  662252578690, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  517983049060, 0, 662272697620, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 0, 662272697365, 0, 0, 0, 0, 0,
  0, 0, 517983049030, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147390055, 0, 728033743975, 0, 0,
  0, 0, 0, 0, 0, 0, 662265218680, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700638848905,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004865, 15729124673, 18916942625, 23211909921, 0, 0, 0,
  41392043585, 43797407041, 0, 0, 15729124370, 18916942610, 23211909906, 27180378498, 31743781250,
  0, 40926265650, 45507564562, 0, 0, 0, 18875582883, 23153772963, 27180304803,
  31743707555, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373940564, 36946711908, 41392043604, 43797406996, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36946711653, 41392043589, 43797406741, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711878, 0, 45502108998, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 41391576167, 45502108775, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572600, 43789928056,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1182308914, 1450744370, 0,
  0, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450713876, 0, 0, 0, 2586973540, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2586973285
]⟩

private def group52_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563175503, group52_pathWords30, 3, [1, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 40
  validPaths := (show group52_pathWords30.checked 17901563175503 = true from checked_of_cells (cells := group52_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w884, some w143, none, some w32132, some w11, none, none,
  some w7438, some w2, some w136, some w661, some w13350, none, some w19790, some w8095, none, none, none, some w1026,
  some w13283, none, some w30884, none, none, some w0, none, none, none, none, some w7, some w344,
  some w3707, none, some w2920, some w667, none, none, none, none, none, some w4, some w30882, none,
  some w1101, some w13498, none, none, none, none, none, none, some w4200, none, some w3090, none,
  none, none, none, none, none, none, none, some w4648, some w32079, some w19955, none, none,
  none, none, none, none, none, none, some w4653, none, none, none, none, none,
  none, none, none, none, none, some w4657, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w21, none, some w18897, some w13263, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w8583, some w29917, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w29160, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6851, none, some w24727, some w7817, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w3959, some w25096, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6866
]
private def group52_pathWords31 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 444690801745, 508218087985, 0, 662272697425,
  728121033265, 0, 0, 251665990930, 298089816850, 362514326290, 444690797890, 517983000130, 0,
  662252578690, 728120971570, 0, 0, 0, 283826948515, 348503116195, 0, 507964983715,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  508168935460, 0, 662252714020, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 507922457365, 0, 662249698885, 728120959765, 0, 0, 0, 0,
  0, 0, 517983049030, 0, 662252562550, 0, 0, 0, 0,
  0, 0, 0, 0, 591147390055, 662252700295, 728033743975, 0, 0,
  0, 0, 0, 0, 0, 0, 662265218680, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700638848905,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373936709, 0, 40926192405, 45507559957, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41391576167, 45501994087, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43777409673, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371285, 0, 2557886997, 2737337925, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586911847, 2736870503,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736079497
]⟩

private def group52_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563175511, group52_pathWords31, 2, [4, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group52_pathWords31.checked 17901563175511 = true from checked_of_cells (cells := group52_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w1452, some w4628, some w3, some w137, some w529, some w30885, none, some w443, some w5635, none, none,
  some w26, some w2, some w136, some w600, some w6992, none, some w527, some w50, none, none, none, some w476,
  some w6974, none, some w417, none, none, some w4664, none, none, none, none, some w27, some w109,
  some w4846, none, some w62, some w580, none, none, none, none, none, some w31, some w30881, none,
  some w32071, some w7027, none, none, none, none, none, none, some w1454, none, some w5353, none,
  none, none, none, none, none, none, none, some w1529, some w32069, some w604, none, none,
  none, none, none, none, none, none, some w1512, none, none, none, none, none,
  none, none, none, none, none, some w1532, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w86, none, some w13111, some w9412, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2896, some w10355, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w29152, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2282, none, some w24725, some w4130, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w10050, some w14834, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w5785
]
private def group52_pathWords32 : PathTable 10 := ⟨#[
  0, 160096098865, 251665990945, 298089816865, 362514326305, 444690801985, 507966429745, 0, 662272697665,
  728120971825, 0, 0, 251665994770, 298089816850, 362514326290, 444690797650, 517982996050, 0,
  662251595650, 728121033010, 0, 0, 0, 279800416675, 352529648035, 0, 508216641955,
  0, 0, 728120971795, 0, 0, 0, 0, 371390558740, 444690797140,
  508190892820, 0, 662249698900, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 507900500005, 0, 662251665445, 728120955685, 0, 0, 0, 0,
  0, 0, 517982987590, 0, 662251579510, 0, 0, 0, 0,
  0, 0, 0, 0, 591146407015, 662251655815, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249490040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700387190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373940549, 0, 40926188325, 45507559717, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41390593127, 45502108775, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776365193, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371045, 0, 2557886757, 2843881797, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586973287, 2843874407,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736018057
]⟩

private def group52_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563175567, group52_pathWords32, 2, [4, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group52_pathWords32.checked 17901563175567 = true from checked_of_cells (cells := group52_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w137, none, some w30886, none, some w19812, some w2624, none, none,
  some w26, some w2, some w136, some w477, some w9442, none, some w527, some w2623, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  some w3708, none, some w3724, some w397, none, none, none, none, none, some w31, some w30880, none,
  some w1101, some w11788, none, none, none, none, none, none, some w34, none, some w4036, none,
  none, none, none, none, none, none, none, some w39, some w32151, some w19952, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w851, none, some w4807, some w142,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w28452, some w10355, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w29313, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w14577, none, some w1615, some w2964, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w10050, some w14834, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4127
]
private def group52_pathWords33 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 362514326305, 0, 507967608865, 0, 662318774305,
  728120972065, 0, 0, 251665994770, 298089816850, 362514326290, 444690813970, 517983265810, 0,
  662251595650, 728120972050, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508209758740, 0, 662320939540, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 507899320885, 0, 662249698885, 728120955445, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662318426230, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662320714375, 728031777895, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 32373953554,
  0, 40926204690, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40837010535, 45502108775, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43845423753, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1985194370, 0, 2557891346, 2844222482, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586973287, 2843874407,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2740195977
]⟩

private def group52_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563175695, group52_pathWords33, 2, [1, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group52_pathWords33.checked 17901563175695 = true from checked_of_cells (cells := group52_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w100, some w3873, none, some w19812, some w2624, none, none,
  none, some w2, some w136, none, none, none, none, some w2623, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w67, none, none, none, none, none, some w4, some w211, none,
  some w1101, some w3012, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w19952, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w340, some w14, none, none, none,
  some w5032, some w141, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w73, none, none, none, some w162, some w365, none, none, none, none,
  none, none, none, none, some w5031, some w4388, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4115,
  some w5766, none, none, none, some w772, some w1843, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w23644, none, none, none, some w2432, some w5787,
  none, none, none, none, none, none, none, none, some w17671, some w7817, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25165
]
private def group52_pathWords34 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 444690813985, 517983265825, 0, 662318774305,
  728120972065, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 728120972050, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 662249698885, 728120959285, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031777895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18916942625, 23211909921, 0, 0, 0,
  40926204705, 45507564321, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909924,
  0, 0, 0, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 0, 0, 0, 40926191925, 45507559989, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1161467937, 1416069681, 0, 0,
  0, 2557891361, 2844222497, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1393723236, 0, 0, 0, 2557891364, 2740353060, 0, 0, 0,
  0, 0, 0, 0, 0, 2557887029, 2737337925, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2740339337
]⟩

private def group52_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563175703, group52_pathWords34, 2, [0, 3, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group52_pathWords34.checked 17901563175703 = true from checked_of_cells (cells := group52_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w137, none, none, none, some w443, none, none, none,
  some w26, some w2, some w136, none, some w624, none, some w527, some w50, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  some w401, none, some w62, none, none, none, none, none, none, some w31, some w5334, none,
  some w3005, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2876, none, some w340, some w14, none, none, none,
  some w9357, none, none, none, none, some w359, some w15, none, none, none, some w124, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w201, none, none, none, some w4816, none, none, none, none, none,
  none, none, none, none, some w2547, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14445, none, some w1281,
  some w5766, none, none, none, some w24827, none, none, none, none, some w3257, some w829, none,
  none, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4535, none, none, none, some w6072, none,
  none, none, none, none, none, none, none, none, some w24804
]
private def group52_pathWords35 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 362514326305, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 0, 508216715650, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 517983049285, 0, 662272696645, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004865, 0, 18916942625, 23211909921, 0, 0, 0,
  41392043585, 0, 0, 0, 0, 18916942610, 23211909906, 0, 0,
  0, 40926265650, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909908,
  0, 0, 0, 41392043540, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 41392043589, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 598312801, 0, 1164411441, 1416069681, 0, 0,
  0, 2587002721, 0, 0, 0, 0, 1182308914, 1450744370, 0,
  0, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450713876, 0, 0, 0, 2586973780, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2586973765
]⟩

private def group52_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563176463, group52_pathWords35, 2, [0, 1, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group52_pathWords35.checked 17901563176463 = true from checked_of_cells (cells := group52_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w143, none, none, some w11, none, none,
  none, some w2, some w136, none, some w1117, none, none, none, none, none, none, none,
  some w1252, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w401, none, some w62, none, none, none, none, none, none, some w4, some w4405, none,
  some w3723, some w1177, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w3569, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w483, some w3978, some w2123,
  some w79, some w41, none, none, some w17, some w359, some w15, none, some w9275, some w1693, none, none,
  none, none, none, some w2534, some w18174, none, some w248, none, some w16, some w445, none, none,
  none, none, some w73, some w22, some w5815, some w1109, some w5569, some w1506, none, none, none, none,
  none, some w87, some w21, some w8550, some w1709, some w1676, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, some w6515, none, none, none, none, none, none, none, none, some w5282, some w37,
  none, none, none, none, none, none, none, none, none, some w4011, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23465, none,
  some w5766, none, none, none, none, some w1843, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w12484, none, none, none,
  none, some w25681, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w25673
]
private def group52_pathWords36 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 508218087985, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 517983003970, 0,
  0, 0, 0, 0, 0, 0, 361337686435, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 507136016965, 0, 662253830725, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662253683335, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27181750833, 31745153585, 36946724193,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 32373937730,
  36946666818, 0, 0, 0, 0, 0, 18623924643, 22650456483, 0,
  31763630499, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 31696001060, 36946712148, 41390864420, 45507547940, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946712133, 40925999685, 45507547717, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 43778392711, 0,
  0, 0, 0, 0, 0, 0, 0, 41390855208, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43778392713, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983049313, 0, 1416069681, 0, 0,
  0, 0, 2844222497, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1416069651,
  0, 0, 0, 0, 2843887123, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2843874885
]⟩

private def group52_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563176471, group52_pathWords36, 3, [0, 2, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group52_pathWords36.checked 17901563176471 = true from checked_of_cells (cells := group52_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w137, none, some w634, none, some w443, none, none, none,
  some w26, some w2, some w136, none, some w793, none, some w527, some w50, none, none, none, none,
  some w609, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  some w72, none, some w62, none, none, none, none, none, none, some w31, some w4638, none,
  some w1101, some w800, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w5354, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w340, some w14, none, some w8520, none,
  some w9357, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6101, none, some w5538, none, some w584, none, none, none, none, none,
  none, none, some w86, none, some w1288, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w113, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  some w5766, none, some w6846, none, some w11163, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4535, none, some w1685, none, some w14695, none,
  none, none, none, none, none, none, some w2204, none, some w4545, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w10050
]
private def group52_pathWords37 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 362514326305, 0, 517983069505, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 0, 517982995810, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 361086028195, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 507487334725, 0, 662249698885, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662251594375, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18916942625, 23211909921, 0, 32373941825, 0,
  41392043585, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23128023828,
  0, 31717958420, 0, 41392043604, 0, 0, 0, 0, 0,
  0, 0, 32373940549, 0, 40926064965, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 1416069681, 0, 1982372401,
  0, 2586993985, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450713876, 0, 2023371284, 0, 2557879060, 0, 0, 0, 0,
  0, 0, 0, 2023371077, 0, 2557878597, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586973287
]⟩

private def group52_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563177487, group52_pathWords37, 2, [0, 3, 4, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group52_pathWords37.checked 17901563177487 = true from checked_of_cells (cells := group52_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w137, none, none, none, some w443, none, none, none,
  some w26, some w2, some w136, none, some w422, none, some w527, some w50, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  none, none, some w62, none, none, none, none, none, none, some w31, some w3304, none,
  some w3199, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w4206, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4134, none, some w340, some w14, none, none, none,
  some w9357, none, none, none, none, some w359, some w15, none, none, none, some w124, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w5244, none, none, none, some w4375, none, none, none, none, none,
  none, none, none, none, some w564, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23368, none, some w11057,
  some w5768, none, none, none, some w7809, none, none, none, none, some w3257, some w829, none,
  none, none, some w5784, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4535, none, none, none, some w8431, none,
  none, none, none, none, none, none, none, none, some w5498
]
private def group52_pathWords38 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 362514326305, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 0, 517983327250, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 507789189445, 0, 662338806085, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662336443015, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10899121473, 0, 18916942625, 23211909921, 0, 0, 0,
  41392043585, 0, 0, 0, 0, 18916942610, 23211909906, 0, 0,
  0, 40926265650, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23146889748,
  0, 0, 0, 41396175380, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 40926126405, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 681195073, 0, 1178245153, 1446680609, 0, 0,
  0, 2587260961, 0, 0, 0, 0, 1182308914, 1450744370, 0,
  0, 0, 2587251730, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450713876, 0, 0, 0, 2557882900, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557882693
]⟩

private def group52_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563179535, group52_pathWords38, 2, [0, 1, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group52_pathWords38.checked 17901563179535 = true from checked_of_cells (cells := group52_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w1370, some w143, some w1125, some w443, some w11, none, none,
  some w26, some w2, some w285, some w845, some w624, some w745, some w527, some w50, none, none, none, some w1369,
  some w30396, some w859, some w417, none, none, some w0, none, none, none, none, some w27, none,
  none, some w311, some w62, some w2134, none, none, none, none, none, some w31, none, some w13385,
  some w4205, none, none, none, none, none, none, none, some w34, none, some w3004, some w789,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w1987, none, none, none, none, none,
  none, none, none, none, none, some w2053, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1035, none, none, some w124, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1200, some w1055, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, none, some w398, some w14758, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165, some w3135, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w14761
]
private def group52_pathWords39 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 434902833265, 508218087985, 591147587185, 662272697665,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 434890119730, 508216715650, 591146739010,
  662251595650, 728121033010, 0, 0, 0, 298082011555, 371267373475, 434900535715, 508216641955,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 662249698900, 728033752660, 0, 0, 0, 0, 0,
  444690800965, 0, 591147571045, 662251407205, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662272676950, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662254801960, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700472181385,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 27793174850, 0,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 40920884310, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 0, 2557891602, 2736219458, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270, 2843874390, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737051529
]⟩

private def group52_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563200031, group52_pathWords39, 2, [1, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group52_pathWords39.checked 17901563200031 = true from checked_of_cells (cells := group52_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w627, none, some w485, some w13, none, none,
  some w26, some w2, some w824, some w1982, some w624, some w1880, some w527, some w12, none, none, none, some w1369,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  none, some w311, some w62, some w2134, none, none, none, none, none, some w31, none, none,
  some w5086, some w32910, none, none, none, none, none, none, some w34, none, some w3004, some w2406,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w7495, none, none, none, none, none,
  none, none, none, none, none, some w7500, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w51, none, none, none, none, some w85, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w928, some w3549, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w9092, none, none,
  none, none, some w398, some w6868, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w8437, some w9189,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group52_pathWords40 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 508219267105, 0, 662303045665,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 434926880530, 508216715650, 591149754130,
  662251595650, 728121033490, 0, 0, 0, 298082011555, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 662249698900, 728033752660, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662298593125, 728033924965, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662272676950, 728115590230, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662303043880, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701244052105,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18630613554, 0, 0, 0,
  0, 40926266130, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 41391584852, 45502002772, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1135183634, 0, 0,
  0, 0, 2557891602, 2739234578, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2587002644, 2844201524, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group52_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563200047, group52_pathWords40, 2, [1, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group52_pathWords40.checked 17901563200047 = true from checked_of_cells (cells := group52_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w1370, some w627, some w1125, some w485, some w13, none, none,
  none, some w2, none, some w1982, none, some w1880, none, some w12, none, none, none, some w1369,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w311, some w62, some w2134, none, none, none, none, none, some w4, none, some w6208,
  none, some w13488, none, none, none, none, none, none, some w5, none, some w2132, some w789,
  none, none, none, none, none, none, none, some w6, none, some w325, none, none,
  none, none, none, none, none, none, some w7495, none, none, none, none, none,
  none, none, none, none, none, some w7500, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w448, none, some w10238,
  some w80, some w41, none, none, some w17, some w51, some w15, none, some w1619, none, some w85, some w204,
  none, none, none, none, some w2209, none, some w248, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w1820, some w928, some w3549, none, none, none, none,
  none, some w87, some w21, some w958, some w5570, some w1241, none, none, none, none, none, none,
  some w96, some w23, some w1200, some w1390, none, none, none, none, none, none, none, some w115,
  some w35, some w2028, none, none, none, none, none, none, none, none, some w140, some w7979,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, none, some w193, some w5225, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612, some w5509, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w12665
]
private def group52_pathWords41 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434902833265, 508219267105, 591147587185, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 434926880530, 0, 591149754130,
  0, 728121033490, 0, 0, 0, 298082011555, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 662249698900, 728033752660, 0, 0, 0, 0, 0,
  444690797125, 0, 591149537125, 0, 728034908005, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662254920790, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662303043880, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701244052105,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27793175585, 0, 36946859633,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 31763704194,
  0, 40926266130, 45507564594, 0, 0, 0, 0, 23204104611, 0,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946671188, 41391584852, 45502002772, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946712421, 41390932549, 45507228229, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40920884310, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45502121319, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43827753256,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  0, 2557891617, 2737067633, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830, 2843882582, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739017609
]⟩

private def group52_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563200055, group52_pathWords41, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group52_pathWords41.checked 17901563200055 = true from checked_of_cells (cells := group52_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, none, none, none,
  some w26, some w2, none, some w845, some w624, none, some w527, some w50, none, none, none, some w1369,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, some w344,
  none, some w311, some w3006, some w2134, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w3004, none,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w130, some w139, some w14, none, none, none,
  some w8586, some w1204, none, none, some w436, some w5797, some w15, some w5530, some w6913, none, some w124, some w88,
  none, none, none, some w4985, some w2209, some w755, some w2255, none, some w123, some w93, none, none,
  none, none, some w201, some w82, some w895, some w1820, some w28756, some w4822, none, none, none, none,
  none, some w400, some w86, some w958, some w4177, some w8631, none, none, none, none, none, none,
  some w479, some w90, some w11520, some w1055, none, none, none, none, none, none, none, some w662,
  some w113, some w2605, none, none, none, none, none, none, none, none, some w711, some w114,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w8437, some w3521,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w3961
]
private def group52_pathWords42 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 434890119730, 508216715650, 0,
  662251595650, 728121033010, 0, 0, 0, 298082011555, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 591147398740, 662272697620, 728033752660, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662272676950, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 15729124673, 18630613553, 23211909921, 0, 0, 0,
  41392043601, 43797407041, 0, 0, 15729124626, 18546727474, 23211909906, 27136662066, 31760558466,
  0, 40926265650, 45507564562, 0, 0, 0, 17538976163, 23204104611, 27180304803,
  31760484771, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373940564, 36946671188, 41392042324, 43797406996, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36946712421, 41392042309, 45502109541, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 41392042326, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 45502109031, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2587002644, 2844222740, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736088969
]⟩

private def group52_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563200079, group52_pathWords42, 3, [3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group52_pathWords42.checked 17901563200079 = true from checked_of_cells (cells := group52_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, some w143, some w1125, none, some w11, none, none,
  none, some w2, none, some w661, none, some w745, none, none, none, none, none, some w1369,
  none, some w30645, none, none, none, some w0, none, none, none, none, some w7, some w13316,
  some w3707, some w311, some w2920, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w19686, some w2132, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w1987, none, none, none, none, none,
  none, none, none, none, none, some w2053, none, none, none, none, none, none,
  none, none, none, none, none, some w971, none, some w139, some w14, some w483, some w1690, none,
  some w79, some w41, none, none, some w436, some w5797, some w15, some w5530, some w1413, none, some w1694, some w1132,
  none, none, none, none, some w2209, none, some w2255, none, some w16, some w1251, none, none,
  none, none, some w14949, some w22, some w895, some w1820, some w1225, some w1131, none, none, none, none,
  none, some w400, some w21, some w958, some w5570, some w1241, none, none, none, none, none, none,
  some w479, some w23, some w11520, some w1390, none, none, none, none, none, none, none, some w15230,
  some w35, some w2605, none, none, none, none, none, none, none, none, some w15333, some w3413,
  none, none, none, none, none, none, none, none, none, some w15396, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, some w2431, some w2740,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612, some w11225, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6866
]
private def group52_pathWords43 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 508218087985, 591147587185, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 591146739010,
  0, 0, 0, 0, 0, 298082011555, 0, 442738313635, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 434186593060,
  508168935460, 591147398740, 662252714020, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591147585910, 662254920790, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662254801960, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700472181385,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 0, 18630613553, 23211909921, 27181750833, 32373941329, 0,
  40926265905, 45507564577, 0, 0, 15729124626, 18546727474, 23211909906, 27136662066, 32373937474,
  0, 41390925122, 45507563826, 0, 0, 0, 0, 23204104611, 0,
  31760484771, 0, 40926265875, 45507563811, 0, 0, 0, 0, 21869732644,
  27793174820, 32373940564, 36946671188, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 36946712421, 41390932549, 45507228229, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 41392042326, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36946724119, 41390589287, 45502109031, 0,
  0, 0, 0, 0, 0, 0, 0, 41391772024, 43779511336,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793061769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 2557890852, 2844201764, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830, 2843881814, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736079497
]⟩

private def group52_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563200087, group52_pathWords43, 3, [3, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 45
  validPaths := (show group52_pathWords43.checked 17901563200087 = true from checked_of_cells (cells := group52_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, some w443, none, none, none,
  some w26, some w2, none, some w845, some w624, none, some w527, some w50, none, none, none, some w1369,
  none, some w30644, some w417, none, none, some w56, none, none, none, none, some w27, some w13317,
  some w4846, some w13388, some w62, some w580, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w13387, some w3004, none,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w8485, some w2598, some w9315,
  none, some w1037, none, none, some w10112, some w51, some w15, some w1224, some w1270, some w7377, some w124, some w88,
  none, none, none, some w6441, some w2209, some w755, some w27049, none, some w123, some w176, none, none,
  none, none, some w201, some w82, some w352, some w1820, some w1116, some w920, none, none, none, none,
  none, some w146, some w86, some w958, some w4177, some w8631, none, none, none, none, none, none,
  some w159, some w90, some w18952, some w5597, none, none, none, none, none, none, none, some w10237,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w18951, some w114,
  none, none, none, none, none, none, none, none, none, some w19082, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w24708
]
private def group52_pathWords44 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 434890119730, 508216715650, 0,
  662251595650, 728121033010, 0, 0, 0, 298082011555, 0, 442722584995, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 434390009620,
  508190892820, 591147656980, 662249698900, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147647350, 662272676950, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27149375601, 31761930801, 36946728561,
  0, 45507564081, 0, 0, 15729103954, 18630613554, 23211909906, 27180378498, 32373937234,
  36946671186, 40926265650, 45507564562, 0, 0, 0, 18557143459, 23204104611, 27180304803,
  30405724579, 0, 40926265635, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 32373936724, 36946671188, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 36946712421, 41392042309, 45502109541, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 41390932566, 45507228246, 0, 0,
  0, 0, 0, 0, 0, 36946727959, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41390925096, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43779510921, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2557555286
]⟩

private def group52_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563200143, group52_pathWords44, 3, [1, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group52_pathWords44.checked 17901563200143 = true from checked_of_cells (cells := group52_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1370, some w143, some w1125, none, some w11, none, none,
  none, some w2, none, none, none, some w745, none, none, none, none, none, some w1369,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w7471, some w62, some w2134, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w2132, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w1987, none, none, none, none, none,
  none, none, none, none, none, some w2053, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w483, some w2598, some w9315,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, some w7377, some w1694, none,
  none, none, none, some w6441, some w2209, some w7319, some w248, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w1820, some w11513, some w8637, none, none, none, none,
  none, some w146, some w21, some w958, some w5570, some w1241, none, none, none, none, none, none,
  some w159, some w23, some w18952, some w5597, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w18951, some w3413,
  none, none, none, none, none, none, none, none, none, some w19082, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, some w149, none, none, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w2740,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w10098
]
private def group52_pathWords45 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434902833265, 508218087985, 591147587185, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 0, 0, 0, 0, 298082011555, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146738980, 662249698900, 728033752660, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662254920790, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662254801960, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700472181385,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27181750833, 31761930801, 36946728561,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36946671186, 41390925122, 0, 0, 0, 0, 18557143459, 23204104611, 27147078051,
  31763630499, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36946671188, 41390925092, 45507228244, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946712421, 41390932549, 45507228229, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390932566, 45507228246, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390925096, 43779511336,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43779510921, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 1737073441, 0,
  0, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844201764, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844201558
]⟩

private def group52_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563200151, group52_pathWords45, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group52_pathWords45.checked 17901563200151 = true from checked_of_cells (cells := group52_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, none, none, none,
  some w26, some w2, none, some w477, some w624, none, some w527, some w50, none, none, none, some w1369,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, some w30639,
  some w3708, some w311, some w3724, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w3004, some w32911,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w18005, some w130, some w139, some w14, some w2252, some w4341, none,
  some w1905, some w141, none, none, none, some w4563, some w15, some w4569, some w851, some w4796, some w124, some w142,
  none, none, none, none, some w2209, some w755, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, some w27041, some w18738, some w684, some w4824, none, none, none, none,
  none, some w18310, some w86, some w958, some w4177, some w8631, none, none, none, none, none, none,
  some w18400, some w90, some w28460, some w5877, none, none, none, none, none, none, none, some w268,
  some w113, some w29924, none, none, none, none, none, none, none, none, some w18973, some w114,
  none, none, none, none, none, none, none, none, none, some w19111, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, none, some w1615, some w2207, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w24706, some w3815, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4127
]
private def group52_pathWords46 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 444690813970, 508216715650, 0,
  662251595650, 728121033010, 0, 0, 0, 298082011555, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 442692641620,
  508209758740, 591147398740, 662320939540, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662272676950, 728034001270, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10899117681, 15729124673, 18630613553, 23211909921, 27793175873, 31763109921, 0,
  41395058721, 45507564321, 0, 0, 0, 18583488274, 23211909906, 27173422866, 32373953554,
  36946929426, 40926265650, 45507564306, 0, 0, 0, 0, 23204104611, 27180304803,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 30375781204, 36946929428, 40926261780, 43845648916, 0, 0, 0, 0,
  0, 27668290101, 32373940549, 36946712421, 41392042309, 45502109541, 0, 0, 0,
  0, 0, 0, 30375781206, 36946711638, 40839233910, 45507224406, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45502125079, 0,
  0, 0, 0, 0, 0, 0, 0, 41395056936, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43845620361, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 0, 2557891346, 2844222770, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2557551446, 2843874134, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2740195977
]⟩

private def group52_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563200271, group52_pathWords46, 3, [1, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 46
  validPaths := (show group52_pathWords46.checked 17901563200271 = true from checked_of_cells (cells := group52_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w143, some w1125, none, some w11, none, none,
  none, some w2, none, none, none, some w745, none, none, none, none, none, some w1369,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, some w6981,
  none, some w7002, some w62, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w10435, some w2132, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w1987, none, none, none, none, none,
  none, none, none, none, none, some w2053, none, none, none, none, none, none,
  none, none, none, none, none, some w18005, none, some w139, some w14, some w483, some w281, none,
  some w1905, some w141, none, none, some w17, some w4563, some w15, some w4569, none, some w4796, some w1694, some w142,
  none, none, none, none, some w2209, none, some w248, none, some w16, some w92, none, none,
  none, none, some w10124, some w22, some w2077, some w1820, some w162, some w365, none, none, none, none,
  none, some w18310, some w21, some w958, some w5570, some w1241, none, none, none, none, none, none,
  some w18400, some w23, some w1200, some w5877, none, none, none, none, none, none, none, some w10241,
  some w35, some w29928, none, none, none, none, none, none, none, none, some w18973, some w3413,
  none, none, none, none, none, none, none, none, none, some w19111, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4115,
  none, some w149, none, none, none, some w3963, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w8442,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3815
]
private def group52_pathWords47 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 508218087985, 591147587185, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 0, 0, 0, 0, 298082011555, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 434774765860,
  0, 591150870820, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591150719350, 662254920790, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662254801960, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700472181385,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10899117681, 0, 18630613553, 23211909921, 27181750833, 32373953569, 0,
  41395058721, 45507564321, 0, 0, 15729124674, 18583488274, 23211909906, 27173422866, 0,
  36946929426, 41390925122, 45507564306, 0, 0, 0, 0, 23204104611, 0,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 22457905444,
  27793174820, 31763109924, 36946671188, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27668290101, 32373936709, 36946712421, 41390932549, 45507228229, 0, 0, 0,
  0, 0, 0, 30375781206, 36946650198, 40920884310, 45507224406, 0, 0,
  0, 0, 0, 0, 0, 36946919959, 41390589287, 45502190359, 0,
  0, 0, 0, 0, 0, 0, 0, 41395056936, 43779511336,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43845620361, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1161467937, 0, 1737073441, 0,
  0, 0, 2740353057, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2740351268, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2843874134
]⟩

private def group52_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563200279, group52_pathWords47, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 53
  validPaths := (show group52_pathWords47.checked 17901563200279 = true from checked_of_cells (cells := group52_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, none, none, none,
  some w26, some w2, some w730, some w845, some w624, none, some w527, some w50, none, none, none, some w1369,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  some w401, some w311, some w19805, some w2134, none, none, none, none, none, some w31, none, none,
  some w3005, none, none, none, none, none, none, none, some w34, none, some w3004, none,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, none, none, none,
  none, some w1204, none, none, none, some w1540, some w15, some w1224, none, none, some w124, some w88,
  none, none, none, some w2534, some w2209, some w755, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, some w2291, some w1109, some w4816, some w11611, none, none, none, none,
  none, some w239, some w86, some w958, some w4177, some w5290, none, none, none, none, none, none,
  some w232, some w90, none, some w1055, none, none, none, none, none, none, none, some w268,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6382, none, none,
  none, none, some w398, some w2963, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w8437, some w17789,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2486
]
private def group52_pathWords48 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 434890119730, 508216715650, 0,
  662251595650, 728121033010, 0, 0, 0, 298082011555, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 591147398740, 662272677460, 728033752660, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662272696645, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662272676950, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 0, 0, 0,
  0, 43797407041, 0, 0, 0, 17556871730, 23211909906, 27180378498, 0,
  0, 40926265650, 45507564562, 0, 0, 0, 18623924643, 23204104611, 27180304803,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373937748, 36946712148, 41392043540, 45502109268, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946712421, 41392042309, 43797406021, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1098422834, 0, 0,
  0, 0, 2557891602, 2844221746, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2587002644, 2737337876, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736875401
]⟩

private def group52_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563201039, group52_pathWords48, 3, [1, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group52_pathWords48.checked 17901563201039 = true from checked_of_cells (cells := group52_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, some w1370, some w143, some w1125, none, some w11, none, none,
  some w15513, some w2, none, none, some w1117, some w745, none, none, none, none, none, some w1369,
  some w1252, some w859, some w30812, none, none, some w0, none, none, none, none, some w7, none,
  some w401, some w311, some w19805, some w2134, none, none, none, none, none, some w4, some w4405, none,
  some w3723, some w1177, none, none, none, none, none, none, some w5, none, some w2132, some w789,
  none, none, none, none, none, none, none, some w15649, some w3569, none, none, none,
  none, none, none, none, none, none, some w1987, none, none, none, none, none,
  none, none, none, none, none, some w2053, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5815, some w1109, some w5569, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w115,
  some w28734, none, none, none, none, none, none, none, none, none, some w5282, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, some w24445, some w8428, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2527, some w24652, none, none, none, none, none, none, none,
  none, none, some w4755
]
private def group52_pathWords49 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 434902833265, 508218087985, 591147587185, 0,
  728121033265, 0, 0, 251665671490, 298089816850, 0, 0, 517983003970, 591146739010,
  0, 0, 0, 0, 0, 298082011555, 361337686435, 434900535715, 487030163875,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 591147398740, 662272677460, 728033752660, 0, 0, 0, 0, 0,
  444690797125, 507136016965, 0, 662253830725, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662254920790, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591147587095, 662253683335, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662254801960, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700472181385,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 31696001060, 36946712148, 41390864420, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41391773207, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390855208, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 2309166676, 2557874980, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309169511, 2552518167, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586973816
]⟩

private def group52_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563201047, group52_pathWords49, 2, [3, 6, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group52_pathWords49.checked 17901563201047 = true from checked_of_cells (cells := group52_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, some w443, none, none, none,
  some w26, some w2, some w698, some w845, some w793, none, some w527, some w50, none, none, none, some w1369,
  some w30283, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  some w72, some w311, some w6215, some w2706, none, none, none, none, none, some w31, some w4638, some w15650,
  none, some w800, none, none, none, none, none, none, some w34, none, some w3004, none,
  none, none, none, none, none, none, none, some w13389, some w5354, some w604, none, none,
  none, none, none, none, none, none, some w13429, none, none, none, none, none,
  none, none, none, none, none, some w13456, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6092, some w2803, some w14, none, none, some w1067,
  none, some w1204, none, none, none, some w51, some w15, some w1224, none, some w1273, some w124, some w88,
  none, none, none, some w26117, some w2209, some w755, none, none, some w123, some w5872, none, none,
  none, none, some w6101, some w82, some w5538, some w18732, some w3409, some w1451, none, none, none, none,
  none, some w6900, some w86, some w958, some w1288, some w1359, none, none, none, none, none, none,
  some w232, some w90, none, some w1055, none, none, none, none, none, none, none, some w268,
  some w13131, some w29933, none, none, none, none, none, none, none, none, some w5849, some w13180,
  none, none, none, none, none, none, none, none, none, some w5287, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4535, none, none, none, none, some w5514,
  none, none, none, none, none, none, none, none, none, some w4130
]
private def group52_pathWords50 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 434890119730, 517982995810, 0,
  662251595650, 728121033010, 0, 0, 0, 298082011555, 361169586595, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 591147398740, 662254921300, 728115652180, 0, 0, 0, 0, 0,
  444690800965, 507487334725, 591147725125, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662272676950, 0, 0, 0, 0,
  0, 0, 0, 0, 591147717655, 662251594375, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662270460280, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700722714505,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15728796993, 18625370673, 23211909921, 0, 0, 36946732353,
  0, 43797407041, 0, 0, 0, 18630613554, 23211909906, 27180378498, 0,
  36946658658, 40926265650, 45507564562, 0, 0, 0, 17572202915, 23204104611, 27180304803,
  0, 0, 40926265635, 45502321683, 0, 0, 0, 0, 23128023828,
  27793175060, 31717958420, 36946732820, 40920884820, 45507552020, 0, 0, 0, 0,
  0, 26450997573, 32373940549, 36946712421, 40926064965, 45507551557, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391903767, 45502321687, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724648, 43795169656,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776303753, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450713876, 0, 0, 0, 0, 2844221972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2843881797
]⟩

private def group52_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563202063, group52_pathWords50, 3, [3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group52_pathWords50.checked 17901563202063 = true from checked_of_cells (cells := group52_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, none, none, none,
  some w26, some w2, some w30284, some w845, some w422, none, some w32158, some w50, none, none, none, some w1369,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  some w8026, some w311, some w62, some w3204, none, none, none, none, none, some w31, some w3304, none,
  some w3199, some w374, none, none, none, none, none, none, some w34, none, some w3004, none,
  none, none, none, none, none, none, none, some w39, some w4206, some w32913, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4134, some w130, some w1519, some w14, none, some w1503, none,
  none, some w5594, none, none, none, some w51, some w15, some w1224, none, some w607, some w124, some w88,
  none, none, none, none, some w2209, some w755, none, none, some w123, some w93, none, none,
  none, none, some w5244, some w82, some w4340, some w1820, some w4375, some w546, none, none, none, none,
  none, some w6107, some w86, some w28117, some w564, some w5584, none, none, none, none, none, none,
  some w232, some w90, none, some w1055, none, none, none, none, none, none, none, some w9322,
  some w28461, some w1144, none, none, none, none, none, none, none, none, some w4374, some w114,
  none, none, none, none, none, none, none, none, none, some w3856, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2204, none, some w5498, some w4130, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w24838, some w2873, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6420
]
private def group52_pathWords51 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 361169660290, 434890119730, 517983327250, 0,
  662336444290, 728121033010, 0, 0, 0, 298082011555, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  486012499540, 591147398740, 662249698900, 728115590740, 0, 0, 0, 0, 0,
  444690800965, 507789189445, 0, 662338806085, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662272676950, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662336443015, 728034071575, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10899121473, 15729124673, 18626549793, 23211909921, 0, 32373957953, 0,
  0, 45502129473, 0, 0, 0, 18630613554, 23211909906, 27180378498, 0,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 0, 23204104611, 27180304803,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23146889748,
  27793175060, 31736824340, 36946671188, 41396175380, 45507555860, 0, 0, 0, 0,
  0, 26752852293, 32373940549, 36946997573, 40926126405, 43863515461, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946990103, 40839304215, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41396027688, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861152393, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371077, 0, 2557882693, 2843881797, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2587251735, 2843874151,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2741441161
]⟩

private def group52_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563204111, group52_pathWords51, 3, [4, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 44
  validPaths := (show group52_pathWords51.checked 17901563204111 = true from checked_of_cells (cells := group52_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w11639, some w1370, some w59, some w1125, some w10452, some w11, none, none,
  none, some w2, none, none, none, some w745, none, some w3740, none, none, none, some w1369,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  some w8026, some w311, some w62, some w3204, none, none, none, none, none, some w4, none, some w3312,
  none, some w18, none, none, none, none, none, none, some w5, none, some w2132, some w789,
  none, none, none, none, none, none, none, some w3086, none, some w8757, none, none,
  none, none, none, none, none, none, some w1987, none, none, none, none, none,
  none, none, none, none, none, some w2053, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1519, some w14, some w483, none, some w188,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w254, none, some w4802, none,
  none, none, none, none, some w2209, none, some w248, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w3844, some w4002, some w165, none, none, none, none,
  none, some w87, some w21, some w958, some w160, some w1241, none, none, none, none, none, none,
  some w96, some w23, some w1200, some w1390, none, none, none, none, none, none, none, some w115,
  some w4614, none, none, none, none, none, none, none, none, none, some w140, some w3413,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, none, none, none, some w2017, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1442, some w2740,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6420
]
private def group52_pathWords52 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361458447985, 434902833265, 517983327265, 591147587185, 662336448625,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 728115668290, 0, 0, 0, 298082011555, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  486012499540, 591147398740, 662249698900, 728115590740, 0, 0, 0, 0, 0,
  444690797125, 0, 591151960645, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662254920790, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591151841815, 0, 728035058455, 0, 0,
  0, 0, 0, 0, 0, 0, 662254801960, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700472181385,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18626549793, 23211909921, 27181750833, 0, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  0, 40920900930, 0, 0, 0, 0, 0, 23204104611, 0,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946997540, 40920823380, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946712421, 40926122565, 45507228229, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40920884310, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41396027927, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43779511336,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 0, 0,
  0, 2587251745, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557882660, 2844201764, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2741441161
]⟩

private def group52_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563204119, group52_pathWords52, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group52_pathWords52.checked 17901563204119 = true from checked_of_cells (cells := group52_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w137, none, none, none, some w443, none, none, none,
  some w26, some w2, some w136, some w845, some w624, none, some w527, some w50, none, none, none, some w1369,
  some w13287, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  none, some w311, some w62, some w2134, none, none, none, none, none, some w31, some w833, some w3310,
  some w1101, some w15764, none, none, none, none, none, none, some w34, none, some w3004, none,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w359, some w15, none, none, none, some w124, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w201, none, none, none, some w928, none, none, none, none, none,
  none, none, none, none, some w4177, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6382, some w829, none,
  none, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4535, none, none, none, some w8437, none,
  none, none, none, none, none, none, none, none, some w24645
]
private def group52_pathWords53 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 362514326305, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 434890119730, 508216715650, 0,
  662251595650, 728121033010, 0, 0, 0, 298082011555, 362506520995, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 662249698900, 728033752660, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 591147398725, 662249698885, 728033752645, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662272676950, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18916942610, 23211909906, 0, 0,
  0, 40926265650, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909908,
  0, 0, 0, 41391584852, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 41392042309, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1098422834, 1450744370, 0,
  0, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450713876, 0, 0, 0, 2587002644, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2552329797
]⟩

private def group52_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563208207, group52_pathWords53, 2, [1, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group52_pathWords53.checked 17901563208207 = true from checked_of_cells (cells := group52_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w1370, some w143, some w1125, none, some w11, none, none,
  none, some w2, some w136, none, none, some w745, none, none, none, none, none, some w1369,
  some w13287, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w311, some w62, some w2134, none, none, none, none, none, some w4, some w211, some w3310,
  some w1101, some w15764, none, none, none, none, none, none, some w5, none, some w2132, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w1987, none, none, none, none, none,
  none, none, none, none, none, some w2053, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w483, some w3978, some w8552,
  some w79, some w41, none, none, some w17, some w359, some w15, none, none, some w6930, some w1694, none,
  none, none, none, some w14936, some w2209, some w7862, some w248, none, some w16, some w445, none, none,
  none, none, some w73, some w22, none, some w1820, some w928, some w3549, none, none, none, none,
  none, some w87, some w21, some w7927, some w5570, some w1241, none, none, none, none, none, none,
  some w321, some w23, some w15329, some w5596, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w15328, some w3413,
  none, none, none, none, none, none, none, none, none, some w13170, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5766, none, none, some w751, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631
]
private def group52_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 434902833265, 508218087985, 591147587185, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 591146739010,
  0, 0, 0, 0, 0, 298082011555, 362506520995, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 662249698900, 728033752660, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591147398725, 662249698885, 728033752645, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662254920790, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662254801960, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700472181385,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27181750833, 31745153585, 36946724465,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 0,
  36946671170, 41390925122, 0, 0, 0, 0, 18909137315, 23204104611, 26878642595,
  31763630499, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946671188, 41391584852, 45502002772, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946671173, 41390932549, 45507228229, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 41390932550, 45507228230, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390924840, 43779511336,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43779506825, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416069681, 0, 0,
  2271560241, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637
]⟩

private def group52_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563208215, group52_pathWords54, 3, [0, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group52_pathWords54.checked 17901563208215 = true from checked_of_cells (cells := group52_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w182, some w143, some w499, some w443, some w11, none, none,
  some w26, some w2, some w285, some w636, some w624, some w549, some w527, some w50, none, none, none, none,
  none, some w458, some w417, none, none, some w0, none, none, none, none, some w27, none,
  none, some w97, some w62, none, none, none, none, none, none, some w31, none, some w4414,
  some w4205, none, none, none, none, none, none, none, some w34, none, none, some w506,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w5628, none, none, none, none, none,
  none, none, none, none, none, some w5912, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w17, none, none, some w1035, none, none, none, some w88,
  none, none, none, none, none, some w755, none, none, none, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w943, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w7761, none, none, some w312,
  none, none, none, some w1760, none, none, none, none, none, some w17352, none, none,
  none, some w11236, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3135
]
private def group52_pathWords55 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 434906896945, 508218087985, 591147787585, 662272697665,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 434886056050, 508216715650, 591146538610,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 434884807075, 508216641955,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591146526565, 662251407205, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662251595560, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420878985,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15729124674, 0, 0, 27793174850, 0,
  0, 0, 45507564562, 0, 0, 0, 0, 0, 27180304803,
  0, 0, 0, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 826632066, 0, 0, 1737073426,
  0, 0, 0, 2844222786, 0, 0, 0, 0, 0,
  1698859427, 0, 0, 0, 2844206099, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2843874390
]⟩

private def group52_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563232799, group52_pathWords55, 2, [1, 2, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group52_pathWords55.checked 17901563232799 = true from checked_of_cells (cells := group52_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w65, some w6533, some w3, some w30398, some w797, some w627, some w721, some w485, some w13, none, none,
  some w26, some w2, some w824, some w636, some w624, some w549, some w527, some w12, none, none, none, none,
  none, some w458, some w417, none, none, some w6596, none, none, none, none, some w27, none,
  none, some w97, some w62, none, none, none, none, none, none, some w31, none, some w4649,
  some w5086, none, none, none, none, none, none, none, some w34, none, none, some w506,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w5628, none, none, none, none, none,
  none, none, none, none, none, some w5912, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1845, some w1619, none, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w232, none, none, some w943, none, none, none, none, none, none, none, none,
  none, some w1144, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  some w6399, none, none, some w3648, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5489, none, none, some w3135, none, none, none, none,
  none, none, none, none, none, some w936
]
private def group52_pathWords56 : PathTable 10 := ⟨#[
  0, 153168078145, 251660821825, 298089816865, 371288810305, 434926880545, 508219267105, 591149754145, 662303045665,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 434886056050, 508216715650, 591146538610,
  662251595650, 728121033490, 0, 0, 0, 0, 0, 434884807075, 508216641955,
  0, 0, 728038265875, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591149475685, 662298593125, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662251595560, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420878985,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 27793175570, 31763704194,
  0, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 0, 0, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  2023371794, 0, 0, 2736019058, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2015564886, 0, 0, 2843874390, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2736866663
]⟩

private def group52_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563232815, group52_pathWords56, 2, [1, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group52_pathWords56.checked 17901563232815 = true from checked_of_cells (cells := group52_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w65, some w6533, some w3, none, none, none, some w499, some w443, none, none, none,
  some w26, some w2, none, some w636, some w624, some w549, some w527, some w50, none, none, none, some w30190,
  none, some w458, some w417, none, none, some w6596, none, none, none, none, some w27, some w344,
  none, some w3311, some w3006, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w506,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w5628, none, none, none, none, none,
  none, none, none, none, none, some w5912, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w130, some w139, some w14, none, none, some w4359,
  some w1299, some w11613, none, none, some w436, some w51, some w15, some w4145, some w6913, some w3842, some w124, some w88,
  none, none, none, some w1419, some w767, some w755, some w2255, none, some w8569, some w93, none, none,
  none, none, some w201, some w82, some w895, some w407, some w6502, some w29934, none, none, none, none,
  none, some w400, some w86, some w284, some w282, some w929, none, none, none, none, none, none,
  some w479, some w90, some w774, some w2903, none, none, none, none, none, none, none, some w662,
  some w113, some w2605, none, none, none, none, none, none, none, none, some w18947, some w8598,
  none, none, none, none, none, none, none, none, none, some w19077, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w398, some w1641, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w3961
]
private def group52_pathWords57 : PathTable 10 := ⟨#[
  0, 153168078145, 251660821825, 298089816865, 0, 0, 0, 591147787585, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 434886056050, 508216715650, 591146538610,
  662251595650, 728121033010, 0, 0, 0, 280623221155, 0, 434884807075, 508216641955,
  0, 0, 728038265875, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 591147787540, 662272697620, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662251595560, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420878985,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 15729124673, 18630613553, 23211909921, 0, 0, 36946736721,
  41391973697, 45502391617, 0, 0, 15729124626, 18630613554, 23211909906, 27132598386, 31760558466,
  36946663026, 40926265650, 45507564562, 0, 0, 0, 18630216099, 22567946659, 27180304803,
  31760484771, 0, 40843498515, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373940564, 36946736724, 41391973652, 45502391572, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36946650981, 41390606181, 45507293509, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 40921928790, 45507293526, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 45502109031, 0,
  0, 0, 0, 0, 0, 0, 0, 41390794536, 43776304936,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43777421961, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2557891602, 2844222738, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736088969
]⟩

private def group52_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563232847, group52_pathWords57, 3, [1, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 43
  validPaths := (show group52_pathWords57.checked 17901563232847 = true from checked_of_cells (cells := group52_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, some w143, none, none, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w6191,
  some w3707, some w6207, some w2920, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w5619, some w3090, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w6887, some w139, some w14, some w483, some w1690, some w4359,
  some w79, some w41, none, none, some w436, some w51, some w15, some w4145, some w1413, some w3842, some w4613, some w1132,
  none, none, none, some w1419, none, some w2885, some w2255, none, some w16, some w6531, none, none,
  none, none, some w73, some w22, some w895, some w407, some w1225, some w1131, none, none, none, none,
  none, some w400, some w21, some w284, some w282, none, none, none, none, none, none, none,
  some w479, some w23, some w8582, some w2903, none, none, none, none, none, none, none, some w6138,
  some w35, some w2605, none, none, none, none, none, none, none, none, some w18947, some w37,
  none, none, none, none, none, none, none, none, none, some w19077, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, some w149, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472
]
private def group52_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 508218087985, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 434121574180,
  508168935460, 591146608420, 662252714020, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146599030, 662252562550, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 15729108049, 18630613553, 23211909921, 27181750833, 32373941329, 36946736721,
  40926265905, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 27132598386, 32373937474,
  36946663026, 41390794626, 45507563826, 0, 0, 0, 18630216099, 0, 27131349411,
  31760484771, 0, 40926265875, 45507298579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373940564, 36946736724, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 36946650981, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 41390785142, 45507293526, 0, 0,
  0, 0, 0, 0, 0, 36946662439, 41390589287, 45502109031, 0,
  0, 0, 0, 0, 0, 0, 0, 41390794536, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43777421961, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444
]⟩

private def group52_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563232855, group52_pathWords58, 3, [0, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group52_pathWords58.checked 17901563232855 = true from checked_of_cells (cells := group52_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w65, some w6533, some w3, none, some w529, none, some w499, some w443, none, none, none,
  some w26, some w2, none, some w600, some w624, some w549, some w527, some w50, none, none, none, some w476,
  none, some w458, some w417, none, none, some w6596, none, none, none, none, some w27, some w4404,
  some w4846, some w97, some w62, some w580, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w4647, some w5353, some w506,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w5628, none, none, none, none, none,
  none, none, none, none, none, some w5912, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w2533, some w14, some w2493, some w2598, none,
  some w1299, some w1037, none, none, none, some w51, some w15, some w1224, some w1270, none, some w124, some w88,
  none, none, none, some w1419, some w767, some w755, none, none, some w8569, some w176, none, none,
  none, none, some w5802, some w82, some w352, some w407, some w1116, some w920, none, none, none, none,
  none, some w146, some w86, some w284, some w282, some w929, none, none, none, none, none, none,
  some w159, some w90, some w774, some w943, none, none, none, none, none, none, none, some w5557,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w6154, some w8598,
  none, none, none, none, none, none, none, none, none, some w6957, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165, some w3135, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w5785
]
private def group52_pathWords59 : PathTable 10 := ⟨#[
  0, 153168078145, 251660821825, 298089816865, 0, 444690801985, 0, 591147787585, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 444690797650, 508216715650, 591146538610,
  662251595650, 728121033010, 0, 0, 0, 279800416675, 0, 434884807075, 508216641955,
  0, 0, 728038265875, 0, 0, 0, 0, 371390558740, 434455028500,
  508190892820, 591146415700, 662249698900, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591146537590, 662251579510, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662251595560, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420878985,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18563504689, 23211909921, 27153439281, 31761930801, 0,
  41391973697, 45507564081, 0, 0, 0, 18630613554, 23211909906, 27180378498, 32373937234,
  0, 40926265650, 45507564562, 0, 0, 0, 18630216099, 22567946659, 27180304803,
  0, 0, 40843498515, 45507564051, 0, 0, 0, 0, 22138168084,
  27793175060, 32373936724, 36946736724, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 36946650981, 41390606181, 45507293509, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946658599, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41390723704, 43776304936,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776288649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270, 2843874390, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736018057
]⟩

private def group52_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563232911, group52_pathWords59, 3, [5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 43
  validPaths := (show group52_pathWords59.checked 17901563232911 = true from checked_of_cells (cells := group52_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w65, some w6533, some w3, none, some w30653, none, some w499, some w443, none, none, none,
  some w26, some w2, none, some w477, some w624, some w549, some w527, some w50, none, none, none, none,
  none, some w458, some w417, none, none, some w6596, none, none, none, none, some w27, some w2831,
  some w3708, some w2774, some w3724, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w3877, some w4036, some w506,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w5628, none, none, none, none, none,
  none, none, none, none, none, some w5912, none, none, none, none, none, none,
  none, none, none, none, none, some w3522, some w130, some w1443, some w14, some w1688, some w4341, some w1575,
  some w1905, some w141, none, none, none, some w51, some w15, some w1224, some w851, none, some w124, some w142,
  none, none, none, some w1419, some w767, some w755, none, none, some w8569, some w93, none, none,
  none, none, some w3652, some w82, none, some w407, some w684, some w4824, none, none, none, none,
  none, some w239, some w86, some w284, some w282, some w929, none, none, none, none, none, none,
  some w232, some w90, some w774, some w1195, none, none, none, none, none, none, none, some w3539,
  some w113, some w1389, none, none, none, none, none, none, none, none, some w3851, some w8598,
  none, none, none, none, none, none, none, none, none, some w4383, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w12612, some w3815, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4127
]
private def group52_pathWords60 : PathTable 10 := ⟨#[
  0, 153168078145, 251660821825, 298089816865, 0, 443062826305, 0, 591147787585, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 444690813970, 508216715650, 591146538610,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 434884807075, 508216641955,
  0, 0, 728038265875, 0, 0, 0, 0, 371390558740, 434774766100,
  508209758740, 591150871060, 662320939540, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591150715510, 662318426230, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662251595560, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420878985,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10613306689, 15729124673, 18583488289, 23211909921, 27173422881, 31763109921, 36946929441,
  41395058721, 45507564321, 0, 0, 0, 18630613554, 23211909906, 27180378498, 32373953554,
  0, 40926265650, 45507564306, 0, 0, 0, 18630216099, 22567946659, 27180304803,
  0, 0, 40843498515, 45507564563, 0, 0, 0, 0, 22457905684,
  27793175060, 0, 36946736724, 40926261780, 43845648916, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650981, 41390606181, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36946919719, 41391572327, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 41394901624, 43776304936,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843135369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2557612886, 2843874134, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2740195977
]⟩

private def group52_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563233039, group52_pathWords60, 3, [5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 43
  validPaths := (show group52_pathWords60.checked 17901563233039 = true from checked_of_cells (cells := group52_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w65, some w6533, some w3, none, none, none, some w499, some w443, none, none, none,
  some w26, some w2, some w730, some w636, some w624, some w549, some w527, some w50, none, none, none, some w1952,
  some w30280, some w458, some w417, none, none, some w6596, none, none, none, none, some w27, none,
  some w401, some w97, some w62, some w2570, none, none, none, none, none, some w31, none, some w3436,
  some w3005, none, none, none, none, none, none, none, some w34, none, none, some w506,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w5628, none, none, none, none, none,
  none, none, none, none, none, some w5912, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, none, none, none,
  some w1299, some w11613, none, none, none, some w1540, some w15, some w1224, none, none, some w124, some w88,
  none, none, none, some w2534, some w767, some w755, none, none, some w8569, some w93, none, none,
  none, none, some w201, some w82, some w2291, some w5276, some w4816, some w7433, none, none, none, none,
  none, some w239, some w86, some w284, some w5851, some w929, none, none, none, none, none, none,
  some w232, some w90, some w774, some w943, none, none, none, none, none, none, none, some w268,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w337, some w8598,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w398, some w2963, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25064
]
private def group52_pathWords61 : PathTable 10 := ⟨#[
  0, 153168078145, 251660821825, 298089816865, 0, 0, 0, 591147787585, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 434886056050, 508216715650, 591146538610,
  662251595650, 728121033010, 0, 0, 0, 297982724515, 361153857955, 434884807075, 508216641955,
  0, 0, 728038265875, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 591146415700, 662249698900, 728116696660, 0, 0, 0, 0, 0,
  444690800965, 0, 591147786565, 662272696645, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662251595560, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420878985,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 0, 0, 0,
  41391973697, 45502391617, 0, 0, 0, 17556871730, 23211909906, 27180378498, 0,
  0, 40926265650, 45507564562, 0, 0, 0, 18623924643, 22567946659, 27180304803,
  0, 0, 40843498515, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373937748, 36946736660, 41392043540, 45507286612, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650981, 41391972677, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43776304936,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2557891602, 2844221746, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736157321
]⟩

private def group52_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563233807, group52_pathWords61, 3, [1, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group52_pathWords61.checked 17901563233807 = true from checked_of_cells (cells := group52_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, some w182, some w143, none, none, some w11, none, none,
  none, some w2, none, none, some w1117, none, none, none, none, none, none, some w1952,
  some w1252, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w401, some w97, some w62, some w2570, none, none, none, none, none, some w4, some w4405, some w5082,
  some w3723, some w1177, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w4202, some w3569, none, none, none,
  none, none, none, none, none, none, some w4430, none, none, none, none, none,
  none, none, none, none, none, some w4434, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6886, some w139, some w14, some w483, none, some w2123,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, some w1693, none, none,
  none, none, none, some w2534, some w6100, some w277, some w248, none, some w16, some w6967, none, none,
  none, none, some w73, some w22, some w5815, some w7376, some w5569, some w1506, none, none, none, none,
  none, some w87, some w21, some w284, some w1709, some w1676, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w5568, some w6515, none, none, none, none, none, none, none, none, some w5282, some w5288,
  none, none, none, none, none, none, none, none, none, some w4011, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23467, none,
  some w8382, none, none, none, none, some w17933, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w12481, none, none, none,
  none, some w25684, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w11186
]
private def group52_pathWords62 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 434906896945, 508218087985, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  0, 0, 0, 0, 0, 297982724515, 361337686435, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 591146415700, 662249698900, 728116696660, 0, 0, 0, 0, 0,
  444690797125, 507136016965, 591146676805, 662253830725, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146669095, 662253683335, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662253683320, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700454283145,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15728788833, 18630613553, 23211909921, 27181750833, 0, 36946724193,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36946666818, 0, 0, 0, 0, 0, 18623924643, 23104817571, 27181681059,
  31763630499, 0, 40926265875, 45502191123, 0, 0, 0, 0, 23211909924,
  27793174820, 31696001060, 36946667300, 41390864420, 45507547940, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 40925999685, 45507547717, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390855207, 43778392711, 0,
  0, 0, 0, 0, 0, 0, 0, 41390855208, 43778392696,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43778392713, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983050081, 0, 1411947057, 0, 0,
  0, 0, 2843886945, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1411937811,
  0, 0, 0, 0, 2843899411, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2736157253
]⟩

private def group52_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563233815, group52_pathWords62, 3, [0, 2, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group52_pathWords62.checked 17901563233815 = true from checked_of_cells (cells := group52_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group52_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w65, some w8001, some w3, none, none, some w634, some w499, some w443, none, none, none,
  some w26, some w2, some w698, some w636, some w793, some w549, some w527, some w50, none, none, none, none,
  some w609, some w458, some w417, none, none, some w8092, none, none, none, none, some w27, none,
  some w72, some w97, some w62, none, none, none, none, none, none, some w31, some w4638, none,
  none, some w800, none, none, none, none, none, none, some w34, none, none, some w506,
  none, none, none, none, none, none, none, some w6562, some w5354, some w604, none, none,
  none, none, none, none, none, none, some w5628, none, none, none, none, none,
  none, none, none, none, none, some w5912, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6900, some w86, none, none, some w1359, none, none, none, none, none, none,
  some w232, none, none, some w943, none, none, none, none, none, none, none, none,
  none, some w1144, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w11089, some w2204, none, none, some w4979, none, none,
  none, none, none, none, some w2326, none, none, some w3135, none, none, none, none,
  none, none, none, none, none, some w17770
]
private def group52_pathWords63 : PathTable 10 := ⟨#[
  0, 153168078145, 251665737025, 298089816865, 0, 0, 517983069505, 591147787585, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 434886056050, 517982995810, 591146538610,
  662251595650, 728121033010, 0, 0, 0, 0, 361086028195, 434884807075, 508216641955,
  0, 0, 728116909075, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 591146415700, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 507487334725, 0, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591146538535, 662251594375, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662251595560, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420878985,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 26450997573, 32373940549, 0, 0, 45507551557, 0, 0, 0,
  0, 0, 0, 32373937238, 0, 0, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736585541, 2023371077, 0, 0, 2844205381, 0, 0,
  0, 0, 0, 0, 2023371046, 0, 0, 2843874390, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2736018983
]⟩

private def group52_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563234831, group52_pathWords63, 2, [4, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group52_pathWords63.checked 17901563234831 = true from checked_of_cells (cells := group52_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch4 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group52_seed0, group52_seed1, group52_seed2, group52_seed3, group52_seed4, group52_seed5, group52_seed6, group52_seed7, group52_seed8, group52_seed9, group52_seed10, group52_seed11, group52_seed12, group52_seed13, group52_seed14, group52_seed15, group52_seed16, group52_seed17, group52_seed18, group52_seed19, group52_seed20, group52_seed21, group52_seed22, group52_seed23, group52_seed24, group52_seed25, group52_seed26, group52_seed27, group52_seed28, group52_seed29, group52_seed30, group52_seed31, group52_seed32, group52_seed33, group52_seed34, group52_seed35, group52_seed36, group52_seed37, group52_seed38, group52_seed39, group52_seed40, group52_seed41, group52_seed42, group52_seed43, group52_seed44, group52_seed45, group52_seed46, group52_seed47, group52_seed48, group52_seed49, group52_seed50, group52_seed51, group52_seed52, group52_seed53, group52_seed54, group52_seed55, group52_seed56, group52_seed57, group52_seed58, group52_seed59, group52_seed60, group52_seed61, group52_seed62, group52_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group53_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w2305, some w6533, some w3, none, none, some w30823, some w499, some w443, some w2707, none, none,
  some w26, some w2, none, some w636, some w422, some w549, some w527, some w50, none, none, none, none,
  none, some w458, some w417, none, none, some w6596, none, none, none, none, some w27, none,
  none, some w97, some w62, some w790, none, none, none, none, none, some w31, some w3304, some w2264,
  some w3199, some w374, none, none, none, none, none, none, some w34, none, none, some w506,
  none, none, none, none, none, none, none, some w2094, some w4206, some w604, none, none,
  none, none, none, none, none, none, some w5628, none, none, none, none, none,
  none, none, none, none, none, some w5912, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6107, some w86, none, none, some w5584, none, none, none, none, none, none,
  some w232, none, none, some w943, none, none, none, none, none, none, none, none,
  none, some w1144, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w11089, some w2204, none, none, some w9162, none, none,
  none, none, none, none, some w5489, none, none, some w2329, none, none, none, none,
  none, none, none, none, none, some w12673
]
private def group53_pathWords0 : PathTable 10 := ⟨#[
  0, 169812911425, 251660821825, 298089816865, 0, 0, 491935458625, 591147787585, 662272697665,
  728116716865, 0, 0, 251665994770, 298089816850, 0, 434886056050, 517983327250, 591146538610,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 434884807075, 508216641955,
  0, 0, 728038265875, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 662249698900, 728116573780, 0, 0, 0, 0, 0,
  444690800965, 507789189445, 591151964485, 662338806085, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591151841575, 662336443015, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662251595560, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420878985,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 26752852293, 32373940549, 0, 0, 43863515461, 0, 0, 0,
  0, 0, 0, 32373937238, 0, 0, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736585541, 2023371077, 0, 0, 2741444933, 0, 0,
  0, 0, 0, 0, 2015564886, 0, 0, 2844205366, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2741322023
]⟩

private def group53_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563236879, group53_pathWords0, 2, [4, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group53_pathWords0.checked 17901563236879 = true from checked_of_cells (cells := group53_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w65, some w6533, some w3, some w137, none, none, some w499, some w443, none, none, none,
  some w26, some w2, some w136, some w636, some w624, some w549, some w527, some w50, none, none, none, none,
  some w4397, some w458, some w417, none, none, some w6596, none, none, none, none, some w27, none,
  none, some w97, some w62, none, none, none, none, none, none, some w31, some w833, some w1176,
  some w1101, some w7513, none, none, none, none, none, none, some w34, none, none, some w506,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w5628, none, none, none, none, none,
  none, none, none, none, none, some w5912, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w15, none, none, none, some w124, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2545, some w929, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w29153, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, none,
  none, none, some w398, some w2964, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w12613, some w4979, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w7814
]
private def group53_pathWords1 : PathTable 10 := ⟨#[
  0, 153168078145, 251660821825, 298089816865, 362514326305, 0, 0, 591147787585, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 434886056050, 508216715650, 591146538610,
  662251595650, 728121033010, 0, 0, 0, 0, 370460297635, 434884807075, 508216641955,
  0, 0, 728038265875, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 591146415685, 662249698885, 728116696165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662251595560, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420878985,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 23211909906, 0, 0,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 41390601797, 45507293509, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776373385, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 0,
  0, 0, 2557891602, 2844222482, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557620549, 2844205381, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736023433
]⟩

private def group53_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563240975, group53_pathWords1, 2, [1, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group53_pathWords1.checked 17901563240975 = true from checked_of_cells (cells := group53_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w143, some w107, some w443, some w11, none, none,
  some w26, some w2, some w285, none, some w624, some w473, some w527, some w50, none, none, none, none,
  none, none, some w417, none, none, some w0, none, none, none, none, some w27, none,
  none, none, some w62, some w1191, none, none, none, none, none, some w31, none, none,
  some w4205, some w19958, none, none, none, none, none, none, some w34, none, some w3441, some w457,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w3440, none, none, none, none, none,
  none, none, none, none, none, some w3887, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w483, none, some w1902,
  some w418, some w41, none, none, some w17, some w51, some w15, some w1035, none, some w246, some w1091, some w88,
  none, none, none, none, none, some w755, some w248, none, some w16, some w93, none, none,
  none, none, some w201, some w82, none, none, some w1921, some w2399, none, none, none, none,
  none, some w239, some w86, none, some w5284, some w739, none, none, none, none, none, none,
  some w232, some w90, some w761, some w4620, none, none, none, none, none, none, none, some w268,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w1376, some w4825,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  some w8382, none, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4535, none, none, none, none, some w3138,
  none, none, none, none, none, none, none, none, none, some w9163
]
private def group53_pathWords2 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 508218087985, 591152960545, 662272697665,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 508216715650, 591152960530,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662251407205, 728034785125, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662356235350, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662354346280, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702064890505,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27181750833, 0, 36947060033,
  41397146657, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793174850, 0,
  36947060034, 41397146642, 45507564562, 0, 0, 0, 0, 0, 27180304803,
  31763630499, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 40837019220, 45502133844, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 41397264709, 45507354949, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40922911830, 43880944726, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 43879055656,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 1411947057, 0, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450713876, 0, 0, 0, 0, 2844209684, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2742559045
]⟩

private def group53_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563298335, group53_pathWords2, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group53_pathWords2.checked 17901563298335 = true from checked_of_cells (cells := group53_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w3861, none, some w3, none, none, some w627, none, some w485, some w13, none, none,
  some w26, some w2, some w824, none, some w624, some w473, some w527, some w12, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  none, none, some w62, some w1191, none, none, none, none, none, some w31, none, none,
  some w5086, some w32898, none, none, none, none, none, none, some w34, none, some w3441, some w457,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w3440, none, none, none, none, none,
  none, none, none, none, none, some w3887, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w2668, none, some w1902,
  some w80, some w2764, none, none, none, some w51, some w15, some w1845, some w1619, none, some w85, some w88,
  none, none, none, none, none, some w755, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, none, none, some w1921, some w2399, none, none, none, none,
  none, some w239, some w86, none, some w5284, some w739, none, none, none, none, none, none,
  some w232, some w90, some w761, some w4620, none, none, none, none, none, none, none, some w268,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w337, some w4825,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165, some w3135, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group53_pathWords3 : PathTable 10 := ⟨#[
  0, 174386013505, 0, 298089816865, 0, 0, 508219267105, 0, 662303045665,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 0, 508216715650, 591152960530,
  662251595650, 728121033490, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662298593125, 728031836005, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662356235350, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662354346280, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702064890505,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27182929953, 0, 36947060033,
  40926266145, 43827755041, 0, 0, 0, 18630613554, 23211909906, 27793175570, 31763704194,
  0, 40926266130, 45507564562, 0, 0, 0, 0, 0, 27180304803,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 40837019220, 45502133844, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 41397264709, 45507354949, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40922911830, 43880944726, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43879055656,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270, 2843874390, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group53_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563298351, group53_pathWords3, 3, [5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group53_pathWords3.checked 17901563298351 = true from checked_of_cells (cells := group53_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w3861, none, some w3, none, none, none, none, some w443, some w4662, none, none,
  some w26, some w2, none, none, some w624, some w473, some w527, some w50, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, some w344,
  none, none, some w3006, some w32915, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w3441, some w457,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w3440, none, none, none, none, none,
  none, none, none, none, none, some w3887, none, none, none, none, none, none,
  none, none, none, none, none, some w14869, some w130, some w139, some w14, none, none, some w1902,
  some w6490, some w1204, none, none, some w436, some w51, some w15, some w1224, some w6913, some w3670, some w1091, some w88,
  none, none, none, some w4985, none, some w755, some w2255, none, some w123, some w93, none, none,
  none, none, some w201, some w82, some w895, some w11450, some w28462, some w4822, none, none, none, none,
  none, some w400, some w86, none, some w5284, some w739, none, none, none, none, none, none,
  some w479, some w90, some w13141, some w3416, none, none, none, none, none, none, none, some w662,
  some w113, some w2605, none, none, none, none, none, none, none, none, some w13139, some w4825,
  none, none, none, none, none, none, none, none, none, some w11584, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w398, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w3961
]
private def group53_pathWords4 : PathTable 10 := ⟨#[
  0, 174386013505, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  728034141505, 0, 0, 251665994770, 298089816850, 0, 0, 508216715650, 591152960530,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 0, 662272697620, 728034141460, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662356235350, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662354346280, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702064890505,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10899125841, 15729124673, 18630613553, 23211909921, 0, 0, 36947060033,
  40839374145, 43797407041, 0, 0, 15729124626, 18630613554, 23211909906, 27180378498, 31760558466,
  36947059986, 41397146642, 45507564562, 0, 0, 0, 17538976163, 0, 27180304803,
  31760484771, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373940564, 36947059988, 40839374100, 43797406996, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 0, 41397264709, 45507354949, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 41397264726, 45507354966, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 45502109031, 0,
  0, 0, 0, 0, 0, 0, 0, 41397145896, 43879055656,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879043721, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2557891602, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736088969
]⟩

private def group53_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563298383, group53_pathWords4, 3, [1, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group53_pathWords4.checked 17901563298383 = true from checked_of_cells (cells := group53_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, some w143, some w107, none, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w344,
  some w3707, some w3717, some w2920, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w3090, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w14869, none, some w139, some w14, some w483, some w1690, none,
  some w418, some w41, none, none, some w436, some w51, some w15, none, some w1413, some w3670, some w4613, some w1132,
  none, none, none, none, none, none, some w2255, none, some w16, some w1251, none, none,
  none, none, some w73, some w22, some w895, none, some w6949, some w1131, none, none, none, none,
  none, some w400, some w21, none, some w282, some w189, none, none, none, none, none, none,
  some w479, some w23, some w13141, some w3416, none, none, none, none, none, none, none, some w662,
  some w35, some w15480, none, none, none, none, none, none, none, none, some w13139, some w37,
  none, none, none, none, none, none, none, none, none, some w11584, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, some w149, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14774
]
private def group53_pathWords5 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 508218087985, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  508168935460, 591152959780, 662252714020, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662252562550, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10899125841, 0, 18630613553, 23211909921, 27181750833, 32373941329, 0,
  41397146657, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 0, 32373937474,
  36947059986, 41390794626, 45507563826, 0, 0, 0, 0, 0, 0,
  31760484771, 0, 40926265875, 45507563811, 0, 0, 0, 0, 23211909924,
  27793174820, 32373940564, 0, 41397145892, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 0, 41390606181, 45507351109, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 41397264726, 45507354966, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41390589287, 45502189879, 0,
  0, 0, 0, 0, 0, 0, 0, 41397145896, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879043721, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 1737073441, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2742559062
]⟩

private def group53_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563298391, group53_pathWords5, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group53_pathWords5.checked 17901563298391 = true from checked_of_cells (cells := group53_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w3861, none, some w3, none, some w529, none, none, some w443, some w4662, none, none,
  some w26, some w2, none, some w600, some w624, some w473, some w527, some w50, none, none, none, some w476,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, some w109,
  some w4846, some w2459, some w62, some w580, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w3441, some w457,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w3440, none, none, none, none, none,
  none, none, none, none, none, some w3887, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, none, some w2598, some w1586,
  some w28797, some w1037, none, none, none, some w51, some w15, some w1224, some w1270, none, some w1091, some w88,
  none, none, none, none, none, some w755, none, none, some w123, some w176, none, none,
  none, none, some w201, some w82, some w352, none, some w5035, some w920, none, none, none, none,
  none, some w146, some w86, none, some w5284, some w739, none, none, none, none, none, none,
  some w159, some w90, some w761, some w1003, none, none, none, none, none, none, none, some w200,
  some w113, some w29930, none, none, none, none, none, none, none, none, some w234, some w4825,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w10033, some w2144, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w5785
]
private def group53_pathWords6 : PathTable 10 := ⟨#[
  0, 174386013505, 0, 298089816865, 0, 444690801985, 0, 0, 662272697665,
  728034141505, 0, 0, 251665994770, 298089816850, 0, 444690797650, 508216715650, 591152960530,
  662251595650, 728121033010, 0, 0, 0, 279800416675, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  508190892820, 591152960020, 662249698900, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662356235350, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662354346280, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702064890505,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 0, 31761930801, 36947060001,
  41397265729, 45507564081, 0, 0, 0, 18630613554, 23211909906, 27180378498, 32373937234,
  0, 41397146642, 45507564562, 0, 0, 0, 0, 0, 27180304803,
  0, 0, 40926265635, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 32373936724, 0, 41397146132, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 41397264709, 45507354949, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 40922911830, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41391572327, 45502251319, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43879055656,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2557678166, 2844209750, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736018057
]⟩

private def group53_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563298447, group53_pathWords6, 3, [5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group53_pathWords6.checked 17901563298447 = true from checked_of_cells (cells := group53_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w3861, none, some w3, none, none, none, none, some w443, some w4662, none, none,
  some w26, some w2, none, some w477, some w624, some w473, some w527, some w50, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  some w3708, none, some w3724, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w3441, some w457,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w3440, none, none, none, none, none,
  none, none, none, none, none, some w3887, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w2252, some w4341, some w1902,
  some w1905, some w141, none, none, none, some w51, some w15, some w1224, some w851, none, some w1091, some w142,
  none, none, none, none, none, some w755, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, none, none, some w684, some w4824, none, none, none, none,
  none, some w239, some w86, none, some w5284, some w739, none, none, none, none, none, none,
  some w232, some w90, some w761, some w4620, none, none, none, none, none, none, none, some w268,
  some w113, some w29916, none, none, none, none, none, none, none, none, some w337, some w4825,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, none, some w1615, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165, some w3815, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4127
]
private def group53_pathWords7 : PathTable 10 := ⟨#[
  0, 174386013505, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  728034141505, 0, 0, 251665994770, 298089816850, 0, 444690813970, 508216715650, 591152960530,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508209758740, 0, 662320939540, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662356235350, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662354346280, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702064890505,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27793175873, 31763109921, 36947060033,
  41395058721, 45507564321, 0, 0, 0, 18630613554, 23211909906, 27180378498, 32373953554,
  0, 41397146642, 45507564306, 0, 0, 0, 0, 0, 27180304803,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 40926261780, 43845648916, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 41397264709, 45507354949, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40922911830, 43880944726, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45501990199, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43879055656,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 0, 2557891346, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270, 2843874134, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2740195977
]⟩

private def group53_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563298575, group53_pathWords7, 3, [1, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group53_pathWords7.checked 17901563298575 = true from checked_of_cells (cells := group53_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w3861, none, some w3, none, none, none, none, some w443, some w4662, none, none,
  some w26, some w2, some w730, none, some w624, some w473, some w527, some w50, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  some w401, none, some w15693, some w3741, none, none, none, none, none, some w31, none, none,
  some w3005, some w19957, none, none, none, none, none, none, some w34, none, some w3441, some w457,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w3440, none, none, none, none, none,
  none, none, none, none, none, some w3887, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, none, none, some w1902,
  some w6490, some w1204, none, none, none, some w1540, some w15, some w1224, none, none, some w1091, some w88,
  none, none, none, some w2534, some w5242, some w755, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, some w2291, some w1109, some w4816, some w19278, none, none, none, none,
  none, some w239, some w86, some w11448, some w5284, some w739, none, none, none, none, none, none,
  some w232, some w90, some w761, some w4620, none, none, none, none, none, none, none, some w268,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w337, some w4825,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w5780, some w9163, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w14773
]
private def group53_pathWords8 : PathTable 10 := ⟨#[
  0, 174386013505, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  728034141505, 0, 0, 251665994770, 298089816850, 361154255410, 0, 508216715650, 591152960530,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 662356235860, 728117679700, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662272696645, 728034140485, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662356235350, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662354346280, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702064890505,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 0, 0, 36947060033,
  40839374145, 43797407041, 0, 0, 0, 17556871730, 23211909906, 27180378498, 0,
  0, 41397146642, 45507564562, 0, 0, 0, 18623924643, 22572140963, 27180304803,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373937748, 36946712148, 41392043540, 45502133780, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36947059013, 41397264709, 45507354949, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40922911830, 43880944726, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43879055656,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557681989, 2742559045, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2742424201
]⟩

private def group53_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563299343, group53_pathWords8, 3, [4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group53_pathWords8.checked 17901563299343 = true from checked_of_cells (cells := group53_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w30303, none, some w143, some w107, some w32178, some w11, none, none,
  none, some w2, none, none, some w1117, none, none, some w8093, none, none, none, none,
  some w1252, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w401, none, some w15693, some w3741, none, none, none, none, none, some w4, some w4405, some w7474,
  some w3723, some w1177, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, some w3569, some w32918, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w73, none, some w5815, none, some w5569, some w1506, none, none, none, none,
  none, none, some w21, none, some w9360, some w189, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w28468, some w6515, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4011, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w23700, none, some w515, none, some w24841, some w642,
  none, none, none, none, none, none, some w1139, none, some w2068, some w12677, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307, some w5229, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w14773
]
private def group53_pathWords9 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361458448225, 0, 508218087985, 591152960545, 662356247905,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  0, 728117634370, 0, 0, 0, 0, 361337686435, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 0, 662356235860, 728117679700, 0, 0, 0, 0, 0,
  444690797125, 507136016965, 591152943685, 662253830725, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662253683335, 728035057975, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909924,
  0, 31696001060, 0, 41390864420, 45507547940, 0, 0, 0, 0,
  0, 0, 32373936709, 0, 41397129797, 45507351109, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40840290615, 43778392711, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43778392713, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1444116516, 0, 2023371044, 0, 2587320612, 2844209444, 0, 0, 0,
  0, 0, 0, 2023371333, 0, 2557678149, 2742424133, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831, 2843881831,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2742424201
]⟩

private def group53_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563299351, group53_pathWords9, 2, [3, 4, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group53_pathWords9.checked 17901563299351 = true from checked_of_cells (cells := group53_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w3861, none, some w3, none, none, some w634, none, some w19818, some w4441, none, none,
  some w26, some w2, some w698, none, some w793, some w473, some w527, some w50, none, none, none, none,
  some w609, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  some w72, none, some w62, some w705, none, none, none, none, none, some w31, some w4638, some w3313,
  none, some w800, none, none, none, none, none, none, some w34, none, some w3441, some w457,
  none, none, none, none, none, none, none, some w39, some w5354, some w19960, none, none,
  none, none, none, none, none, none, some w3440, none, none, none, none, none,
  none, none, none, none, none, some w3887, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6092, some w2803, some w14, none, none, some w1067,
  some w6146, some w19120, none, none, none, some w51, some w15, some w1224, none, some w1273, some w1091, some w88,
  none, none, none, some w1173, none, some w755, none, none, some w123, some w5872, none, none,
  none, none, some w6101, some w82, some w5538, some w5020, some w1239, some w1451, none, none, none, none,
  none, some w6900, some w86, none, some w5852, some w739, none, none, none, none, none, none,
  some w232, some w90, some w761, some w4620, none, none, none, none, none, none, none, some w268,
  some w18851, some w1144, none, none, none, none, none, none, none, none, some w5849, some w4825,
  none, none, none, none, none, none, none, none, none, some w5287, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2112, some w936, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group53_pathWords10 : PathTable 10 := ⟨#[
  0, 174386013505, 0, 298089816865, 0, 0, 517983069505, 0, 662356256065,
  728117699905, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 591152960530,
  662251595650, 728121033010, 0, 0, 0, 0, 361086028195, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 662249698900, 728117618260, 0, 0, 0, 0, 0,
  444690800965, 507487334725, 591152947525, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662356235350, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662251594375, 728037146935, 0, 0,
  0, 0, 0, 0, 0, 0, 662354346280, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702064890505,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15728796993, 18625370673, 23211909921, 0, 0, 36946732353,
  40922932545, 43880965441, 0, 0, 0, 18630613554, 23211909906, 27180378498, 0,
  36946658658, 41397146642, 45507564562, 0, 0, 0, 17488644515, 0, 27180304803,
  0, 0, 40926265635, 45502321683, 0, 0, 0, 0, 23128023828,
  27793175060, 31717958420, 36947059220, 40922850900, 45507552020, 0, 0, 0, 0,
  0, 26450997573, 32373940549, 0, 41397133637, 45507354949, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40922911830, 43880944726, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40842379575, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724648, 43879055656,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776303753, 0, 0, 0, 0, 0, 0, 0, 0,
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
  0, 2735892361
]⟩

private def group53_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563300367, group53_pathWords10, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group53_pathWords10.checked 17901563300367 = true from checked_of_cells (cells := group53_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w3861, none, some w3, none, none, none, none, some w443, some w4662, none, none,
  some w26, some w2, none, none, some w422, some w473, some w527, some w3452, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  none, none, some w62, some w1191, none, none, none, none, none, some w31, some w3304, none,
  some w3199, some w374, none, none, none, none, none, none, some w34, none, some w3441, some w457,
  none, none, none, none, none, none, none, some w39, some w4206, some w19953, none, none,
  none, none, none, none, none, none, some w3440, none, none, none, none, none,
  none, none, none, none, none, some w3887, none, none, none, none, none, none,
  none, none, none, none, none, some w4134, some w130, some w1519, some w14, none, some w1503, some w1902,
  some w6490, some w5594, none, none, none, some w51, some w15, some w1224, none, some w607, some w4804, some w88,
  none, none, none, none, none, some w755, none, none, some w123, some w93, none, none,
  none, none, some w5244, some w82, some w4340, none, some w4375, some w546, none, none, none, none,
  none, some w6107, some w86, none, some w564, some w739, none, none, none, none, none, none,
  some w232, some w90, some w761, some w4620, none, none, none, none, none, none, none, some w268,
  some w18848, some w1144, none, none, none, none, none, none, none, none, some w4374, some w4825,
  none, none, none, none, none, none, none, none, none, some w3856, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w17344, some w2204, none, none, some w9163, none, none,
  none, none, none, none, some w5489, none, none, some w3135, none, none, none, none,
  none, none, none, none, none, some w2873
]
private def group53_pathWords11 : PathTable 10 := ⟨#[
  0, 174386013505, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  728034141505, 0, 0, 251665994770, 298089816850, 0, 0, 517983327250, 591152960530,
  662251595650, 728117957650, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690800965, 507789189445, 0, 662338806085, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662356235350, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662336443015, 728031843895, 0, 0,
  0, 0, 0, 0, 0, 0, 662354346280, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702064890505,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10899121473, 15729124673, 18626549793, 23211909921, 0, 32373957953, 36947060033,
  40839374145, 45502129473, 0, 0, 0, 18630613554, 23211909906, 27180378498, 0,
  36946990098, 40923190290, 45507564562, 0, 0, 0, 0, 0, 27180304803,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23146889748,
  27793175060, 31736824340, 0, 41396175380, 45507555860, 0, 0, 0, 0,
  0, 26752852293, 32373940549, 0, 40926126405, 45507354949, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40922911830, 43880944726, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40837076535, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41396027688, 43879055656,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861152393, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1668817221, 2023371077, 0, 0, 2742559045, 0, 0,
  0, 0, 0, 0, 2015564886, 0, 0, 2843874390, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843874151
]⟩

private def group53_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563302415, group53_pathWords11, 3, [4, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group53_pathWords11.checked 17901563302415 = true from checked_of_cells (cells := group53_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w3861, none, some w3, some w137, none, none, none, some w443, some w4662, none, none,
  some w26, some w2, some w136, none, some w624, some w473, some w527, some w50, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  none, none, some w62, some w1191, none, none, none, none, none, some w31, some w833, none,
  some w1101, some w6595, none, none, none, none, none, none, some w34, none, some w3441, some w457,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w3440, none, none, none, none, none,
  none, none, none, none, none, some w3887, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w359, some w15, none, none, none, some w1091, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w201, none, none, none, some w1921, some w2399, none, none, none, none,
  none, none, none, none, some w5284, some w739, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w29343, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3257, some w829, none,
  none, none, some w398, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4535, none, none, none, some w12630, some w3138,
  none, none, none, none, none, none, none, none, some w5780, some w9163, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w7814
]
private def group53_pathWords12 : PathTable 10 := ⟨#[
  0, 174386013505, 0, 298089816865, 362514326305, 0, 0, 0, 662272697665,
  728034141505, 0, 0, 251665994770, 298089816850, 362514326290, 0, 508216715650, 591152960530,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 0, 662249698885, 728031786565, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662356235350, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662354346280, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702064890505,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18916942610, 23211909906, 0, 0,
  0, 41397146642, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909908,
  0, 0, 0, 40837019220, 45502133844, 0, 0, 0, 0,
  0, 0, 0, 0, 41397264709, 45507354949, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43878978185, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1182308914, 1450744370, 0,
  0, 0, 2557891602, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450713876, 0, 0, 0, 2587329044, 2844209684, 0, 0, 0,
  0, 0, 0, 0, 0, 2557681989, 2742559045, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736023433
]⟩

private def group53_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563306511, group53_pathWords12, 2, [1, 3, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group53_pathWords12.checked 17901563306511 = true from checked_of_cells (cells := group53_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w930, some w84, some w143, none, some w443, some w11, none, none,
  some w26, some w2, some w285, some w83, some w624, none, some w527, some w50, none, none, none, none,
  some w4398, none, some w417, none, none, some w0, none, none, none, none, some w27, none,
  none, none, some w62, none, none, none, none, none, none, some w31, none, some w694,
  some w4205, some w5381, none, none, none, none, none, none, some w34, none, some w260, none,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w202, some w483, none, none,
  some w79, some w41, none, none, some w17, some w51, some w203, some w692, none, none, some w124, some w88,
  none, none, none, none, some w2074, some w755, some w248, none, some w16, some w93, none, none,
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
private def group53_pathWords13 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371316005425, 434991899425, 508218087985, 0, 662272697665,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 434991899410, 508216715650, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 371314559395, 0, 508216641955,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 662251407205, 728033740645, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662249698390, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 22675039009, 27181750833, 0, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 23207250339, 27180304803,
  31763630499, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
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

private def group53_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563429407, group53_pathWords13, 3, [4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group53_pathWords13.checked 17901563429407 = true from checked_of_cells (cells := group53_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w4631, some w84, some w627, none, some w485, some w13, none, none,
  some w26, some w2, some w824, some w83, some w624, none, some w527, some w12, none, none, none, none,
  some w4398, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  none, none, some w62, none, none, none, none, none, none, some w31, none, some w694,
  some w5086, some w5381, none, none, none, none, none, none, some w34, none, some w260, none,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w202, some w2668, none, none,
  some w80, some w2764, none, none, none, some w51, some w203, some w1845, some w1619, none, some w85, some w88,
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
private def group53_pathWords14 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 371317184545, 434991899425, 508219267105, 0, 662303045665,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 434991899410, 508216715650, 0,
  662251595650, 728121033490, 0, 0, 0, 0, 371314559395, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 662298593125, 728033740645, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662249698390, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 22675039009, 27182929953, 0, 0,
  40926266145, 43827755041, 0, 0, 0, 18630613554, 22675038994, 27793175570, 31763704194,
  0, 40926266130, 45507564562, 0, 0, 0, 0, 0, 27180304803,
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

private def group53_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563429423, group53_pathWords14, 3, [4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group53_pathWords14.checked 17901563429423 = true from checked_of_cells (cells := group53_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w84, none, none, some w443, none, none, none,
  some w26, some w2, some w5880, some w83, some w624, none, some w527, some w50, none, none, none, some w30242,
  some w4398, some w30662, some w417, none, none, some w56, none, none, none, none, some w27, some w344,
  none, some w11719, some w3006, some w32905, none, none, none, none, none, some w31, none, some w694,
  none, some w5381, none, none, none, none, none, none, some w34, some w11718, some w32127, some w32904,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w51, none, some w692, none, none, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w82, none, none, none, some w4822, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w29256, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3375, none, some w312,
  none, none, none, some w17958, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1569, none, none, none, some w3521,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w11225
]
private def group53_pathWords15 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 434991899425, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 371314633090, 434991899410, 508216715650, 0,
  662251595650, 728121033010, 0, 0, 0, 306638391715, 371314559395, 443540474275, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 591147390580, 662272697620, 728033744500, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 728033740645, 0, 0, 0, 0,
  0, 0, 517983048790, 591147390070, 662272688470, 728033743990, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18630613554, 0, 27186993714, 0,
  0, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793175060, 0, 0, 0, 43797406996, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 43797397846, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1200202514, 0, 1737073426,
  0, 0, 0, 2844214546, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073428, 0, 0, 0, 2844222740, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2843881814
]⟩

private def group53_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563429455, group53_pathWords15, 2, [1, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group53_pathWords15.checked 17901563429455 = true from checked_of_cells (cells := group53_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w930, some w84, some w143, none, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w4032, some w62, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w4201, some w260, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w5231, some w6440, some w139, some w202, some w483, some w27092, none,
  some w79, some w41, none, none, some w17, some w51, some w203, some w692, none, none, none, none,
  none, none, none, some w26237, some w2074, some w26818, some w248, none, some w16, some w6188, none, none,
  none, none, some w73, some w22, some w352, some w7378, some w584, some w326, none, none, none, none,
  none, some w146, some w21, some w1066, some w1922, none, none, none, none, none, none, none,
  some w159, some w23, some w3288, some w3411, none, none, none, none, none, none, none, some w5275,
  some w35, none, none, none, none, none, none, none, none, none, some w5281, some w37,
  none, none, none, none, none, none, none, none, none, some w6510, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, some w2661, some w14711, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2143, some w612, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1867
]
private def group53_pathWords16 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371316005425, 434991899425, 508218087985, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146407540, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146407030, 662249698390, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10007124529, 15729116449, 18630613553, 22675039009, 27181750833, 31225059889, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  0, 0, 0, 0, 0, 0, 19164989859, 23207250339, 27721370019,
  31763630499, 0, 40926265875, 45507432979, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36946728564, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946724709, 41390606149, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41392043094, 43774407766, 0, 0,
  0, 0, 0, 0, 0, 36946650439, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593144, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774199689, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 2309165652, 2586990196, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309165654, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911864
]⟩

private def group53_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563429527, group53_pathWords16, 3, [3, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group53_pathWords16.checked 17901563429527 = true from checked_of_cells (cells := group53_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w84, none, none, some w443, some w32912, none, none,
  some w26, some w2, some w5880, some w83, some w624, some w6564, some w527, some w50, none, none, none, none,
  some w4398, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  some w3708, none, some w3724, some w397, none, none, none, none, none, some w30660, none, some w694,
  none, some w5381, none, none, none, none, none, none, some w30835, none, some w260, some w11785,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w32153, none, none, none, none, none,
  none, none, none, none, none, some w32582, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w202, some w2075, some w27094, some w15232,
  some w28767, some w1335, none, none, none, some w51, some w203, some w692, some w851, none, some w11525, some w1348,
  none, none, none, none, none, some w755, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, none, none, some w684, some w4824, none, none, none, none,
  none, some w239, some w27088, some w2601, some w1922, some w11626, none, none, none, none, none, none,
  some w232, some w90, some w13103, some w7997, none, none, none, none, none, none, none, some w268,
  some w113, some w8629, none, none, none, none, none, none, none, none, some w337, some w29317,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w17665, some w3815, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4127
]
private def group53_pathWords17 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 434991899425, 0, 0, 662272697665,
  728034010945, 0, 0, 251665994770, 298089816850, 371314633090, 434991899410, 508216715650, 591150871570,
  662251595650, 728121033010, 0, 0, 0, 0, 371314559395, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508209758740, 0, 662320939540, 728121029140, 0, 0, 0, 0, 0,
  443474811445, 0, 591147386725, 0, 728033740645, 0, 0, 0, 0,
  0, 0, 498527216470, 0, 662249698390, 728118666070, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662320922920, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701530116745,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 22675039009, 27186993713, 31226239009, 36946929473,
  41394927649, 45507433249, 0, 0, 0, 18630613554, 22675038994, 27186993714, 32373953554,
  0, 41395057682, 45507433234, 0, 0, 0, 0, 0, 27180304803,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 40926261780, 43845648916, 0, 0, 0, 0,
  0, 27793174853, 31157951029, 36946659173, 41390606149, 45507416629, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40923898710, 45507416918, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45501986119, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43845632296,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2557743958, 2843874134, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2740195977
]⟩

private def group53_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563429647, group53_pathWords17, 3, [5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group53_pathWords17.checked 17901563429647 = true from checked_of_cells (cells := group53_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w84, none, none, some w443, none, none, none,
  some w26, some w2, some w7442, some w83, some w624, none, some w19791, some w50, none, none, none, none,
  some w4398, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  some w401, none, some w62, none, none, none, none, none, none, some w31, none, some w5620,
  some w3005, some w32906, none, none, none, none, none, none, some w34, none, some w260, none,
  none, none, none, none, none, none, none, some w5083, none, some w19956, none, none,
  none, none, none, none, none, none, some w5357, none, none, none, none, none,
  none, none, none, none, none, some w5368, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w202, some w2075, none, none,
  none, some w1204, none, none, none, some w1540, some w203, some w18250, none, none, some w124, some w88,
  none, none, none, some w2534, some w26441, some w755, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, some w2291, some w1109, some w4816, some w11611, none, none, none, none,
  none, some w239, some w86, some w28071, some w9354, some w5290, none, none, none, none, none, none,
  some w232, some w90, some w28757, some w1055, none, none, none, none, none, none, none, some w15224,
  some w7955, some w19276, none, none, none, none, none, none, none, none, some w15326, some w8603,
  none, none, none, none, none, none, none, none, none, some w15388, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2380, none,
  none, none, some w398, some w4325, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w24644, some w4130, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w3517
]
private def group53_pathWords18 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 434991899425, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 369710635570, 434991899410, 508216715650, 0,
  662253684610, 728121033010, 0, 0, 0, 0, 371314559395, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147394885, 662272696645, 728033748805, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662249698390, 0, 0, 0, 0,
  0, 0, 0, 0, 591147394375, 0, 728033748295, 0, 0,
  0, 0, 0, 0, 0, 0, 662265287800, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700639954825,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 22675039009, 27186993713, 0, 0,
  0, 43797407041, 0, 0, 0, 17556871730, 22675038994, 26113251890, 0,
  0, 40926265650, 45507564562, 0, 0, 0, 18623924643, 23106914723, 27180304803,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373937748, 36946712148, 41392043540, 45502109268, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946667333, 41391580997, 43797406021, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41392043030, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946666823, 41391580487, 45501998407, 0,
  0, 0, 0, 0, 0, 0, 0, 41390855288, 43789997176,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43778393993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1417189938, 0,
  0, 0, 2557891602, 2844213554, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2552325957, 2843881797, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736867209
]⟩

private def group53_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563430415, group53_pathWords18, 3, [1, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group53_pathWords18.checked 17901563430415 = true from checked_of_cells (cells := group53_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w930, some w84, some w143, none, some w32128, some w11, none, none,
  some w8662, some w2, some w11646, some w83, some w1117, none, some w19791, some w9508, none, none, none, none,
  some w30331, none, some w30836, none, none, some w0, none, none, none, none, some w7, none,
  some w401, none, some w62, none, none, none, none, none, none, some w4, some w4405, some w5620,
  some w3723, some w1177, none, none, none, none, none, none, some w5, none, some w260, none,
  none, none, none, none, none, none, none, some w5083, some w3569, some w19956, none, none,
  none, none, none, none, none, none, some w5357, none, none, none, none, none,
  none, none, none, none, none, some w5368, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w21, none, some w1709, some w1676, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w7955, some w19276, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4011, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1139, none, some w4317, some w17782, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w24643, some w25099, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1842
]
private def group53_pathWords19 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371316005425, 434991899425, 508218087985, 0, 662272689505,
  728121033265, 0, 0, 251665864210, 298089816850, 369697064770, 434991899410, 517983003970, 0,
  662253684610, 728118944050, 0, 0, 0, 0, 362758179235, 0, 499660261795,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 507136016965, 591147394885, 662253830725, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249698390, 0, 0, 0, 0,
  0, 0, 0, 0, 591147394375, 662253683335, 728033748295, 0, 0,
  0, 0, 0, 0, 0, 0, 662265287800, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700639954825,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373936709, 0, 40925999685, 45507547717, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41391580487, 45501998407, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43778392713, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333, 0, 2557874757, 2736875333, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552325447, 2736874823,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735884169
]⟩

private def group53_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563430423, group53_pathWords19, 2, [4, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group53_pathWords19.checked 17901563430423 = true from checked_of_cells (cells := group53_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w658, some w740, some w3, some w15527, some w84, some w11684, none, some w443, some w4867, none, none,
  some w26, some w2, some w698, some w83, some w793, none, some w527, some w50, none, none, none, none,
  some w4398, none, some w417, none, none, some w741, none, none, none, none, some w27, none,
  some w72, none, some w62, none, none, none, none, none, none, some w31, some w4638, some w252,
  some w32073, some w800, none, none, none, none, none, none, some w34, none, some w260, none,
  none, none, none, none, none, none, none, some w186, some w5354, some w604, none, none,
  none, none, none, none, none, none, some w429, none, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w86, none, some w1288, some w1359, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2024, some w1144, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w5287, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2204, none, some w4545, some w4130, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w17708, some w14835, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w3517
]
private def group53_pathWords20 : PathTable 10 := ⟨#[
  0, 164625947185, 251665864225, 298089816865, 362759625265, 434991899425, 499661707825, 0, 662272697665,
  728118944305, 0, 0, 251665994770, 298089816850, 361107130210, 434991899410, 517982995810, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 371314559395, 0, 508216641955,
  0, 0, 728118944275, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 507487334725, 591146411845, 662251733605, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662249698390, 0, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 662251594375, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373940549, 0, 40926064965, 45507551557, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41390597447, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776303753, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371077, 0, 2557878597, 2843881797, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586993991, 2843881799,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736867209
]⟩

private def group53_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563431439, group53_pathWords20, 2, [4, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group53_pathWords20.checked 17901563431439 = true from checked_of_cells (cells := group53_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w30334, some w84, some w30839, none, some w3323, some w208, none, none,
  some w26, some w2, some w4836, some w83, some w422, none, some w527, some w207, none, none, none, none,
  some w4398, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  none, none, some w62, none, none, none, none, none, none, some w31, some w3304, some w694,
  some w3199, some w374, none, none, none, none, none, none, some w34, none, some w260, none,
  none, none, none, none, none, none, none, some w39, some w4206, some w946, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w203, none, some w27099, none, some w1621, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w86, none, some w564, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w10264, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2380, none,
  some w14568, none, some w5784, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2204, none, some w5498, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w24647
]
private def group53_pathWords21 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 362760804385, 434991899425, 499662886945, 0, 662336469025,
  728118944545, 0, 0, 251665994770, 298089816850, 370350257170, 434991899410, 517983327250, 0,
  662251595650, 728118944530, 0, 0, 0, 0, 371314559395, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 507789189445, 591147386725, 662338806085, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662249698390, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662336443015, 728031782215, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 22675038994, 0, 31228930434,
  0, 40924177170, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373940549, 0, 40926126405, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40837014855, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1417189938, 0,
  1947445634, 0, 2587251730, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371077, 0, 2557882693, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552456519
]⟩

private def group53_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563433487, group53_pathWords21, 2, [1, 4, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group53_pathWords21.checked 17901563433487 = true from checked_of_cells (cells := group53_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w1362, some w84, none, none, some w443, none, none, none,
  some w26, some w2, some w1361, some w83, some w624, none, some w527, some w50, none, none, none, none,
  some w4398, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  none, none, some w62, none, none, none, none, none, none, some w31, some w833, some w694,
  some w1101, some w5381, none, none, none, none, none, none, some w34, none, some w260, none,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2876, none, none, some w202, none, none, none,
  some w9357, none, none, none, none, none, some w203, none, none, none, some w124, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2547, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7756, none, none,
  some w14516, none, none, none, some w17711, none, none, none, none, none, some w2380, none,
  none, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w9152
]
private def group53_pathWords22 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 370567389985, 434991899425, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 370567389970, 434991899410, 508216715650, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 371314559395, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 591147386725, 662249698885, 728033740645, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662249698390, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004865, 0, 0, 22675039009, 0, 0, 0,
  41392043585, 0, 0, 0, 0, 0, 22675038994, 0, 0,
  0, 40926265650, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 41392043589, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 598312769, 0, 0, 1447526961, 0, 0,
  0, 2587002689, 0, 0, 0, 0, 0, 1417189938, 0,
  0, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2587002693
]⟩

private def group53_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563437583, group53_pathWords22, 2, [0, 1, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group53_pathWords22.checked 17901563437583 = true from checked_of_cells (cells := group53_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w84, none, none, some w443, none, none, none,
  some w26, some w2, some w5880, some w83, some w624, none, some w527, some w50, none, none, none, some w1369,
  some w4398, some w6543, some w417, none, none, some w56, none, none, none, none, some w27, none,
  none, some w311, some w62, some w2134, none, none, none, none, none, some w31, none, some w694,
  none, some w5381, none, none, none, none, none, none, some w34, some w3001, some w3004, some w32908,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w202, some w2075, none, none,
  none, some w1204, none, none, none, some w51, some w203, some w692, none, none, some w124, some w88,
  none, none, none, none, some w10126, some w755, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, none, some w1820, some w928, some w3549, none, none, none, none,
  none, some w239, some w86, some w4164, some w4177, some w29921, none, none, none, none, none, none,
  some w232, some w90, some w9355, some w1055, none, none, none, none, none, none, none, some w268,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165, some w3135, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w3517
]
private def group53_pathWords23 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 434991899425, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 371314633090, 434991899410, 508216715650, 0,
  662251595650, 728121033010, 0, 0, 0, 298082011555, 371314559395, 434984094115, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 662249698900, 728033752660, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 728033740645, 0, 0, 0, 0,
  0, 0, 517983048790, 591147398230, 662272676950, 728033752150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 22675039009, 27186993713, 0, 0,
  0, 43797407041, 0, 0, 0, 18630613554, 22675038994, 27186993714, 0,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 22667233699, 27180304803,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36946671188, 41391584852, 45502002772, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946712389, 41392042309, 45502109509, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41391584342, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270, 2843874390, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736867209
]⟩

private def group53_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563462159, group53_pathWords23, 3, [5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 40
  validPaths := (show group53_pathWords23.checked 17901563462159 = true from checked_of_cells (cells := group53_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w65, some w6533, some w3, none, some w84, none, some w499, some w443, none, none, none,
  some w26, some w2, some w5880, some w83, some w624, some w549, some w527, some w50, none, none, none, none,
  some w4398, some w458, some w417, none, none, some w6596, none, none, none, none, some w27, none,
  none, some w97, some w62, none, none, none, none, none, none, some w31, none, some w694,
  none, some w5381, none, none, none, none, none, none, some w34, some w905, some w260, some w506,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w5628, none, none, none, none, none,
  none, none, none, none, none, some w5912, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w692, none, none, some w124, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w774, some w943, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, none, some w398, some w4325, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165, some w3135, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25054
]
private def group53_pathWords24 : PathTable 10 := ⟨#[
  0, 153168078145, 251660821825, 298089816865, 0, 434991899425, 0, 591147787585, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 371314633090, 434991899410, 508216715650, 591146538610,
  662251595650, 728121033010, 0, 0, 0, 0, 371314559395, 434884807075, 508216641955,
  0, 0, 728038265875, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 728033740645, 0, 0, 0, 0,
  0, 0, 517983048790, 591146415190, 662249698390, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662251595560, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420878985,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 27186993714, 0,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 0, 2557891602, 2844213554, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270, 2843874390, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736026249
]⟩

private def group53_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563494927, group53_pathWords24, 2, [1, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group53_pathWords24.checked 17901563494927 = true from checked_of_cells (cells := group53_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w3861, none, some w3, none, some w84, none, none, some w443, some w4662, none, none,
  some w26, some w2, some w5880, some w83, some w624, some w473, some w527, some w50, none, none, none, none,
  some w4398, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  none, none, some w62, some w1191, none, none, none, none, none, some w31, none, some w694,
  none, some w5381, none, none, none, none, none, none, some w34, none, some w3441, some w457,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w3440, none, none, none, none, none,
  none, none, none, none, none, some w3887, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w202, some w2075, none, some w1902,
  some w6490, some w1204, none, none, none, some w51, some w203, some w692, none, none, some w1091, some w88,
  none, none, none, none, none, some w755, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, none, none, some w1921, some w2399, none, none, none, none,
  none, some w239, some w86, some w2601, some w5284, some w739, none, none, none, none, none, none,
  some w232, some w90, some w761, some w4620, none, none, none, none, none, none, none, some w268,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w337, some w4825,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165, some w3135, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25193
]
private def group53_pathWords25 : PathTable 10 := ⟨#[
  0, 174386013505, 0, 298089816865, 0, 434991899425, 0, 0, 662272697665,
  728034141505, 0, 0, 251665994770, 298089816850, 371314633090, 434991899410, 508216715650, 591152960530,
  662251595650, 728121033010, 0, 0, 0, 0, 371314559395, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 728033740645, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662356235350, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662354346280, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702064890505,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 22675039009, 27186993713, 0, 36947060033,
  40839374145, 43797407041, 0, 0, 0, 18630613554, 22675038994, 27186993714, 0,
  0, 41397146642, 45507564562, 0, 0, 0, 0, 0, 27180304803,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 40837019220, 45502133844, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946659173, 41397264709, 45507354949, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40922911830, 43880944726, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43879055656,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270, 2843874390, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2742293129
]⟩

private def group53_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563560463, group53_pathWords25, 3, [5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group53_pathWords25.checked 17901563560463 = true from checked_of_cells (cells := group53_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w2156, some w143, none, some w443, some w11, none, none,
  some w26, some w2, some w285, some w5886, some w624, none, some w527, some w50, none, none, none, none,
  none, some w4633, some w417, none, none, some w0, none, none, none, none, some w27, some w782,
  none, none, some w62, none, none, none, none, none, none, some w31, none, none,
  some w4205, none, none, none, none, none, none, none, some w34, some w906, some w32064, some w6230,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w303, none, none, some w124, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w2025, some w1055, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, none, some w398, some w2488, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165, some w3135, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6074
]
private def group53_pathWords26 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 443793578545, 508218087985, 0, 662272697665,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 435815067970, 508216715650, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 443792132515, 508216641955,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662251407205, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 662251407190, 728033740150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 27238441746, 0,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 41390606166, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 0, 2557891602, 2844218386, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270, 2843874390, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736019337
]⟩

private def group53_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563691551, group53_pathWords26, 2, [1, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group53_pathWords26.checked 17901563691551 = true from checked_of_cells (cells := group53_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w11672, some w627, none, some w485, some w13, none, none,
  some w26, some w2, some w824, some w11668, some w624, none, some w527, some w12, none, none, none, none,
  none, some w4633, some w417, none, none, some w56, none, none, none, none, some w27, some w782,
  none, none, some w62, none, none, none, none, none, none, some w31, none, none,
  some w5086, none, none, none, none, none, none, none, some w34, some w906, some w32136, some w6230,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w303, none, none, some w85, some w993,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w2025, some w1055, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, none, some w10037, some w2488, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165, some w3135, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6074
]
private def group53_pathWords27 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 443794757665, 508219267105, 0, 662303045665,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 435815068690, 508216715650, 0,
  662251595650, 728121033490, 0, 0, 0, 0, 0, 443792132515, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662298593125, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 662298593110, 728033740150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 27238441746, 0,
  0, 40926266130, 45507494674, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 41390606166, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 0, 2557821714, 2844218386, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270, 2843874390, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736019337
]⟩

private def group53_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563691567, group53_pathWords27, 2, [1, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group53_pathWords27.checked 17901563691567 = true from checked_of_cells (cells := group53_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w1606, some w627, none, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, some w62, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w7512,
  none, none, none, none, none, none, none, some w6, none, some w325, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w10164, none,
  some w80, some w973, none, none, some w17, some w273, some w15, some w303, some w1619, none, some w85, some w993,
  none, none, none, none, none, some w1869, some w248, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, some w584, some w326, none, none, none, none,
  none, some w87, some w21, none, some w282, none, none, none, none, none, none, none,
  some w96, some w23, some w2025, some w1356, none, none, none, none, none, none, none, some w286,
  some w35, some w6185, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, some w3513, none, none, some w1671, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w7785, none, none, some w5509, none, none, none, none,
  none, none, none, none, none, some w9184
]
private def group53_pathWords28 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 435815068705, 508219267105, 0, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728031774070, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 31477897249, 0,
  40926266145, 45507494689, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 31763704194,
  0, 40926266130, 45507494674, 0, 0, 0, 0, 0, 27737098659,
  31763630499, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390606166, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45501985879, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 2023371809,
  0, 0, 2844218401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2015442006, 0, 0, 2843882582, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843882583
]⟩

private def group53_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563691575, group53_pathWords28, 3, [0, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group53_pathWords28.checked 17901563691575 = true from checked_of_cells (cells := group53_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, none, none, none,
  some w26, some w2, none, some w8018, some w624, none, some w527, some w50, none, none, none, none,
  none, some w4633, some w417, none, none, some w56, none, none, none, none, some w27, some w782,
  none, none, some w3006, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, none, some w6230,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1477, none, none, some w303, some w10162, none, none, some w88,
  none, none, none, none, none, some w755, some w11345, none, none, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w479, none, none, some w1055, none, none, none, none, none, none, none, none,
  none, some w8630, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w9091, none, none, some w312,
  some w23975, none, none, some w2488, none, none, none, none, none, some w23817, some w23974, none,
  none, some w5794, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w6850, none, none, some w11225, none, none, none, none,
  none, none, none, none, none, some w25676
]
private def group53_pathWords29 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 443792206210, 508216715650, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 443792132515, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 662272697620, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 728033740150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15729120274, 0, 0, 27238441746, 31475345794,
  0, 0, 45507564562, 0, 0, 0, 0, 0, 27180304803,
  31475272099, 0, 0, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 0, 0, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45502108759, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983069970, 0, 0, 1737073426,
  1964222850, 0, 0, 2844218386, 0, 0, 0, 0, 0,
  1695713699, 1964149155, 0, 0, 2844218387, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371094, 0, 0, 2843881814, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843881815
]⟩

private def group53_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563691599, group53_pathWords29, 2, [1, 2, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group53_pathWords29.checked 17901563691599 = true from checked_of_cells (cells := group53_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2156, some w143, none, none, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  some w3707, none, some w2920, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w3090, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w4339, none,
  some w79, some w41, none, none, some w436, some w273, some w15, some w303, some w1413, none, some w4613, some w1132,
  none, none, none, some w10114, none, some w26826, some w2255, none, some w16, some w333, none, none,
  none, none, some w432, some w22, some w27115, none, some w1225, some w1131, none, none, none, none,
  none, some w400, some w21, none, some w282, none, none, none, none, none, none, none,
  some w479, some w23, some w2025, some w29920, none, none, none, none, none, none, none, some w286,
  some w35, some w2605, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, some w14444, none, some w1281,
  none, some w149, none, none, none, none, none, none, none, some w2242, none, some w312,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472
]
private def group53_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 443793578545, 508218087985, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  508168935460, 0, 662252714020, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662252562550, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 31476718129, 0,
  40926265905, 45507564577, 0, 0, 15729124626, 18648507154, 23211909906, 27238441746, 32373937474,
  0, 41390794626, 45507563826, 0, 0, 0, 17739254179, 0, 27733952931,
  31760484771, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 31427565604, 0, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 41390606166, 45502109046, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45502109031, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 598312785, 0, 1164411441, 0, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 1165531698, 0, 1737073426,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444
]⟩

private def group53_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563691607, group53_pathWords30, 3, [0, 1, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group53_pathWords30.checked 17901563691607 = true from checked_of_cells (cells := group53_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, some w443, none, none, none,
  some w26, some w2, none, some w600, some w624, none, some w527, some w50, none, none, none, some w476,
  none, some w4633, some w417, none, none, some w56, none, none, none, none, some w27, some w782,
  some w4846, none, some w62, some w580, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, some w5353, some w6230,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w273, none, some w303, none, none, some w124, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w82, none, none, some w1116, some w920, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w2025, some w1055, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2242, none, some w312,
  none, none, some w398, some w2488, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w11083, none, none, some w3132, some w10100,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165, some w3135, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w5785
]
private def group53_pathWords31 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 444690797650, 508216715650, 0,
  662251595650, 728121033010, 0, 0, 0, 279800416675, 0, 443792132515, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  508190892820, 0, 662249698900, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 662251579510, 728033740150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18648507154, 0, 27238441746, 0,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793175060, 0, 0, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 41390606166, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1165531698, 0, 1737073426,
  0, 0, 2557891602, 2844218386, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1702372116, 0, 0, 2557891092, 2844217876, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270, 2843874390, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736018057
]⟩

private def group53_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563691663, group53_pathWords31, 2, [1, 3, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group53_pathWords31.checked 17901563691663 = true from checked_of_cells (cells := group53_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, none, none, none,
  some w26, some w2, none, some w477, some w624, none, some w527, some w50, none, none, none, none,
  none, some w4633, some w417, none, none, some w56, none, none, none, none, some w27, some w782,
  some w3708, none, some w3724, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, some w4036, some w6230,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w273, none, some w303, none, none, some w124, some w142,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w82, none, none, some w684, some w8642, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w2025, some w1055, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2242, none, some w312,
  none, none, some w1615, some w7838, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w11083, none, none, some w14693, some w25172,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165, some w3815, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4127
]
private def group53_pathWords32 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 444690813970, 508216715650, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 443792132515, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  508209758740, 0, 662320939540, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 662318426230, 728033740150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18648507154, 0, 27238441746, 0,
  0, 40926265650, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793175060, 0, 0, 40926261780, 45507490324, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 41390606166, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1165531698, 0, 1737073426,
  0, 0, 2557891346, 2844218130, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1702372116, 0, 0, 2557817364, 2740421140, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270, 2843874134, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2740195977
]⟩

private def group53_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563691791, group53_pathWords32, 2, [1, 3, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group53_pathWords32.checked 17901563691791 = true from checked_of_cells (cells := group53_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, none, none, none,
  some w26, some w2, some w730, some w13315, some w624, none, some w527, some w50, none, none, none, some w30220,
  none, some w4633, some w417, none, none, some w56, none, none, none, none, some w27, some w782,
  some w401, some w13384, some w32130, some w32907, none, none, none, none, none, some w31, none, none,
  some w3005, none, none, none, none, none, none, none, some w34, some w906, some w32129, some w6230,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w273, none, some w303, none, none, some w124, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w82, none, none, some w4816, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w2025, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2242, none, some w312,
  none, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w11083, none, none, some w6072, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165
]
private def group53_pathWords33 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 417777359410, 508216715650, 0,
  662251595650, 728121033010, 0, 0, 0, 298333669795, 0, 443792132515, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  517983049300, 591147394900, 662272693780, 728033748820, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662272696645, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 662272693270, 728033740150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18648507154, 0, 27238441746, 0,
  0, 40926265650, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793175060, 0, 0, 41392043540, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 41390606166, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1165531698, 0, 1737073426,
  0, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1702372116, 0, 0, 2586973780, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270
]⟩

private def group53_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563692559, group53_pathWords33, 2, [1, 3, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group53_pathWords33.checked 17901563692559 = true from checked_of_cells (cells := group53_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w2156, some w143, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  some w72, some w5080, some w62, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w4339, none,
  some w79, some w41, none, none, some w17, some w273, some w15, some w303, none, none, none, none,
  none, none, none, some w26187, some w319, some w1869, some w248, none, some w16, some w333, none, none,
  none, none, some w432, some w22, some w582, some w266, some w584, some w326, none, none, none, none,
  none, some w87, some w21, some w6483, some w282, none, none, none, none, none, none, none,
  some w96, some w23, some w2025, none, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  some w3806, some w149, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3510, some w472, none, none, none, none,
  none, none, none, none, none, some w11080
]
private def group53_pathWords34 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 443793578545, 508218087985, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  517982987860, 591146411860, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 31476718129, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  0, 0, 0, 0, 0, 0, 18645944739, 22588918179, 27737098659,
  31763630499, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 32373941844, 36946650708, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650741, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390606166, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 1468637985, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1468637988, 1737073444, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1648007285
]⟩

private def group53_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563693591, group53_pathWords34, 3, [0, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group53_pathWords34.checked 17901563693591 = true from checked_of_cells (cells := group53_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, some w32914, none, none,
  some w26, some w2, none, some w11659, some w422, some w11722, some w527, some w50, none, none, none, none,
  none, some w4633, some w417, none, none, some w56, none, none, none, none, some w27, some w782,
  some w30855, none, some w32161, some w10481, none, none, none, none, none, some w31, some w3304, none,
  some w3199, some w374, none, none, none, none, none, none, some w30850, some w906, none, some w11786,
  none, none, none, none, none, none, none, some w39, some w4206, some w604, none, none,
  none, none, none, none, none, none, some w32165, none, none, none, none, none,
  none, none, none, none, none, some w32591, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w10162, none, some w15339, some w4627,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w113, some w8630, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3856, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w23988, none, some w24718, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w9151, some w12721, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6074
]
private def group53_pathWords35 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  728034080065, 0, 0, 251665994770, 298089816850, 0, 428045980690, 517983327250, 591151977490,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 443792132515, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  504183226900, 0, 662336668180, 728120046100, 0, 0, 0, 0, 0,
  444690800965, 507789189445, 0, 662338806085, 728120893765, 0, 0, 0, 0,
  0, 0, 503604353590, 591147386230, 0, 728119906870, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662336443015, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662338617640, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701813232265,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 31475345794,
  0, 41396163602, 45507502866, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41391572327, 45502108759, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861152393, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1969465730, 0, 2557829906, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586973271, 2843874391,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736019337
]⟩

private def group53_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563695631, group53_pathWords35, 2, [1, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group53_pathWords35.checked 17901563695631 = true from checked_of_cells (cells := group53_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w5606, some w59, some w4650, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, some w62, some w4663, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, some w185, none, some w4442,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w27124, some w188,
  some w6948, some w4185, none, none, some w17, some w273, some w15, some w303, some w254, some w6934, none, some w4627,
  none, none, none, none, none, some w1869, some w248, none, some w16, some w333, none, none,
  none, none, some w432, some w22, some w27125, none, some w6148, some w165, none, none, none, none,
  none, some w87, some w21, none, some w160, some w475, none, none, none, none, none, none,
  some w27118, some w23, some w5565, some w5301, none, none, none, none, none, none, none, some w286,
  some w35, some w29911, none, none, none, none, none, none, none, none, some w28786, some w37,
  none, none, none, none, none, none, none, none, none, some w29334, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, some w149, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w1051,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w25044
]
private def group53_pathWords36 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 428045980705, 517983327265, 591151977505, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 662249698900, 728120045860, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728119910710, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 31511451681, 36946990113,
  41396163617, 45507502881, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 32373957954,
  36946998594, 0, 45507502866, 0, 0, 0, 0, 0, 27737098659,
  31763630499, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 31511451684, 0, 40925278500, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 31476718134, 36946650198, 40925143350, 45507494454, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45501986391, 0,
  0, 0, 0, 0, 0, 0, 0, 41396163624, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43863327369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 1737073441, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2735900502
]⟩

private def group53_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563695639, group53_pathWords36, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group53_pathWords36.checked 17901563695639 = true from checked_of_cells (cells := group53_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w1798, some w137, some w2033, none, none, some w443, none, none, none,
  some w26, some w1797, some w136, some w2032, some w624, none, some w32070, some w50, none, none, none, none,
  some w30464, some w4633, some w417, none, none, some w56, none, none, none, none, some w27, some w782,
  none, none, some w62, none, none, none, none, none, none, some w31, some w833, some w6563,
  some w1101, some w32902, none, none, none, none, none, none, some w34, some w906, some w9484, some w6230,
  none, none, none, none, none, none, none, some w5900, none, some w32901, none, none,
  none, none, none, none, none, none, some w5907, none, none, none, none, none,
  none, none, none, none, none, some w5914, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w239, none, none, some w2547, some w2126, none, none, none, none, none, none,
  none, none, some w13132, some w11564, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w11089, none, none, some w7280, some w4130, none, none,
  none, none, none, none, none, none, some w1165, some w25675, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6074
]
private def group53_pathWords37 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 302116348705, 362514326305, 430965367585, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 302116348690, 362514326290, 430965367570, 508216715650, 0,
  662251657090, 728121033010, 0, 0, 0, 0, 375341091235, 443792132515, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 591147386485, 662249698885, 728033740405, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 662249698630, 728033740150, 0, 0, 0,
  0, 0, 0, 0, 591147386455, 0, 728033740375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265161080, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637927305,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793174853, 0, 0, 41392043589, 43774408261, 0, 0, 0,
  0, 0, 0, 0, 0, 41392043334, 43774408006, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736585541, 0, 0, 2586973285, 2843881797, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270, 2843881798, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736019337
]⟩

private def group53_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563699727, group53_pathWords37, 2, [4, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group53_pathWords37.checked 17901563699727 = true from checked_of_cells (cells := group53_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, none, none, none,
  some w26, some w2, none, some w845, some w624, none, some w527, some w50, none, none, none, some w1369,
  none, some w4633, some w417, none, none, some w56, none, none, none, none, some w27, some w782,
  none, some w311, some w62, some w2134, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, some w3004, some w6230,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w273, none, some w303, none, none, some w124, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w82, none, none, some w928, some w3549, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w2025, some w1055, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6382, none, some w312,
  none, none, some w398, some w2488, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w11083, none, none, some w8437, some w10064,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165, some w3135, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6074
]
private def group53_pathWords38 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 434890119730, 508216715650, 0,
  662251595650, 728121033010, 0, 0, 0, 298082011555, 0, 443792132515, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 591147398740, 662249698900, 728033752660, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 662272676950, 728033740150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18648507154, 0, 27238441746, 0,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793175060, 0, 0, 41391584852, 45502002772, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 41390606166, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1098422834, 0, 1737073426,
  0, 0, 2557891602, 2844218386, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1702372116, 0, 0, 2587002644, 2736879188, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270, 2843874390, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736019337
]⟩

private def group53_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563724303, group53_pathWords38, 2, [1, 3, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group53_pathWords38.checked 17901563724303 = true from checked_of_cells (cells := group53_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2156, some w143, some w1125, none, some w11, none, none,
  none, some w2, none, none, none, some w745, none, none, none, none, none, some w1369,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w311, some w62, some w2134, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w2132, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w1987, none, none, none, none, none,
  none, none, none, none, none, some w2053, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w4339, some w8551,
  some w79, some w41, none, none, some w17, some w273, some w15, some w303, none, some w10236, some w1694, none,
  none, none, none, some w26186, some w2209, some w26758, some w248, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, some w1820, some w928, some w3549, none, none, none, none,
  none, some w87, some w21, some w958, some w5570, some w1241, none, none, none, none, none, none,
  some w96, some w23, some w1200, some w1390, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w28714, some w3413,
  none, none, none, none, none, none, none, none, none, some w29168, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, some w149, none, none, none, some w1671, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w2740,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w25674
]
private def group53_pathWords39 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 443793578545, 508218087985, 591147587185, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 0, 0, 0, 0, 298082011555, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591147398740, 662249698900, 728033752660, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662254920790, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662254801960, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700472181385,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 31476718129, 36946724209,
  40926265905, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  36946670914, 41390925122, 0, 0, 0, 0, 18640701859, 23204104611, 27230636451,
  31763630499, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 36946671188, 41391584852, 45502002772, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946712421, 41390932549, 45507228229, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40920884310, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390920744, 43779511336,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43779441289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 1737073441, 0,
  0, 0, 2844218401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844201764, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2843875158
]⟩

private def group53_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563724311, group53_pathWords39, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group53_pathWords39.checked 17901563724311 = true from checked_of_cells (cells := group53_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w65, some w6533, some w3, none, none, none, some w499, some w443, none, none, none,
  some w26, some w2, none, some w636, some w624, some w549, some w527, some w50, none, none, none, none,
  none, some w4633, some w417, none, none, some w6596, none, none, none, none, some w27, some w782,
  none, some w97, some w62, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, none, some w506,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w5628, none, none, none, none, none,
  none, none, none, none, none, some w5912, none, none, none, none, none, none,
  none, none, none, none, none, some w4763, some w130, some w274, some w14, some w302, none, some w6932,
  some w1299, some w11613, none, none, some w1477, some w273, some w15, some w303, some w10162, some w5558, some w124, some w88,
  none, none, none, some w1419, some w767, some w755, some w11345, none, some w8569, some w93, none, none,
  none, none, some w1582, some w82, none, some w407, some w343, some w326, none, none, none, none,
  none, some w239, some w86, some w284, some w282, some w929, none, none, none, none, none, none,
  some w232, some w90, some w774, some w943, none, none, none, none, none, none, none, some w1552,
  some w113, some w8630, none, none, none, none, none, none, none, none, some w28698, some w8598,
  none, none, none, none, none, none, none, none, none, some w29148, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w398, some w2488, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6074
]
private def group53_pathWords40 : PathTable 10 := ⟨#[
  0, 153168078145, 251660821825, 298089816865, 0, 0, 0, 591147787585, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 434886056050, 508216715650, 591146538610,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 443792132515, 508216641955,
  0, 0, 728038265875, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 591146415700, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662251595560, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420878985,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004609, 15729124673, 18648507169, 23211909921, 27238441761, 0, 36946736449,
  41391973697, 45502391617, 0, 0, 15729120274, 18648507154, 23211909906, 27238441746, 31475345794,
  36946658674, 40926265650, 45507564562, 0, 0, 0, 18630216099, 22567946659, 27180304803,
  31475272099, 0, 40843498515, 45507564563, 0, 0, 0, 0, 23498207764,
  27793175060, 0, 36946736724, 41390601812, 43774408276, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650981, 41390606181, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572327, 45502108759, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724904, 43776304936,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776307849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2557891602, 2844218386, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736019337
]⟩

private def group53_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563757071, group53_pathWords40, 3, [1, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 43
  validPaths := (show group53_pathWords40.checked 17901563757071 = true from checked_of_cells (cells := group53_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w3861, none, some w3, none, none, none, none, some w443, some w4662, none, none,
  some w26, some w2, none, some w8018, some w624, some w473, some w527, some w50, none, none, none, none,
  none, some w4633, some w417, none, none, some w56, none, none, none, none, some w27, some w782,
  none, none, some w62, some w1191, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, some w3441, some w457,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w3440, none, none, none, none, none,
  none, none, none, none, none, some w3887, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w273, none, some w303, none, none, some w1091, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w82, none, none, some w1921, some w2399, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w761, some w4620, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w29340, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2242, none, some w312,
  none, none, some w398, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w11083, none, none, some w12630, some w3138,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165, some w3135, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6074
]
private def group53_pathWords41 : PathTable 10 := ⟨#[
  0, 174386013505, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  728034141505, 0, 0, 251665994770, 298089816850, 0, 443792206210, 508216715650, 591152960530,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 443792132515, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 662356235350, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662354346280, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702064890505,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18648507154, 0, 27238441746, 0,
  0, 41397146642, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793175060, 0, 0, 40837019220, 45502133844, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 40922911830, 43880944726, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43877929609, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1165531698, 0, 1737073426,
  0, 0, 2557891602, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1702372116, 0, 0, 2587329044, 2844209684, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270, 2843874390, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736019337
]⟩

private def group53_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563822607, group53_pathWords41, 2, [1, 3, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group53_pathWords41.checked 17901563822607 = true from checked_of_cells (cells := group53_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w84, none, none, some w443, none, none, none,
  some w26, some w2, some w5880, some w83, some w624, none, some w527, some w50, none, none, none, none,
  some w4398, some w4633, some w417, none, none, some w56, none, none, none, none, some w27, some w782,
  none, none, some w62, none, none, none, none, none, none, some w31, none, some w694,
  none, some w5381, none, none, none, none, none, none, some w34, some w7472, some w260, some w32903,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1477, none, none, some w303, some w10162, none, none, some w88,
  none, none, none, none, none, some w755, some w11345, none, none, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w232, none, none, some w1055, none, none, none, none, none, none, none, none,
  none, some w8630, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4532, none, none, some w312,
  some w14568, none, none, some w2488, none, none, none, none, none, some w17354, some w17398, none,
  none, some w5794, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5489, none, none, some w3135, none, none, none, none,
  none, none, none, none, none, some w14835
]
private def group53_pathWords42 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 434991899425, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 371314633090, 434991899410, 508216715650, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 371314559395, 443792132515, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 728033740645, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386710, 662249698390, 728033740630, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15729120274, 0, 0, 27238441746, 31475345794,
  0, 0, 45507564562, 0, 0, 0, 0, 0, 27180304803,
  31475272099, 0, 0, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 0, 0, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45502108759, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983069714, 0, 0, 1737073426,
  1947445634, 0, 0, 2844218386, 0, 0, 0, 0, 0,
  1699185171, 1947371939, 0, 0, 2844218387, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2015564886, 0, 0, 2843874390, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843881799
]⟩

private def group53_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563953679, group53_pathWords42, 2, [1, 2, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group53_pathWords42.checked 17901563953679 = true from checked_of_cells (cells := group53_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w930, some w84, some w143, none, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, some w62, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w1560, some w260, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w202, some w302, some w4339, none,
  some w79, some w41, none, none, some w17, some w273, some w203, some w303, none, none, none, none,
  none, none, none, none, some w2074, some w1869, some w248, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, some w584, some w326, none, none, none, none,
  none, some w87, some w21, some w1066, some w1922, none, none, none, none, none, none, none,
  some w96, some w23, some w3288, some w3411, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, some w1813, none, some w2110,
  none, some w149, none, none, none, none, none, none, none, some w3375, none, some w312,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472
]
private def group53_pathWords43 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371316005425, 434991899425, 508218087985, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403670, 662249698390, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 22675039009, 27238441761, 31476718129, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18648507154, 22675038994, 27238441746, 0,
  0, 0, 0, 0, 0, 0, 0, 23207250339, 27737098659,
  31763630499, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 41390606149, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41392043094, 43774407766, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 611883569, 0, 1200202529, 0, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 1200202514, 0, 1737073426,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444
]⟩

private def group53_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563953687, group53_pathWords43, 3, [0, 1, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group53_pathWords43.checked 17901563953687 = true from checked_of_cells (cells := group53_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w627, none, some w485, some w13, none, none,
  none, some w2, none, none, some w7454, none, some w8074, some w12, none, none, none, none,
  none, none, some w1528, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w598, none, none, none, none, none, none, some w4, none, none,
  some w19806, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w3322, some w1610, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w448, some w18434, none,
  some w80, some w41, none, none, some w17, some w51, some w15, some w15005, some w1619, none, some w85, some w13187,
  none, none, none, none, none, some w2167, some w248, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, some w2986, some w1009, none, none, none, none,
  none, some w87, some w21, none, some w1057, some w19105, none, none, none, none, none, none,
  some w96, some w23, some w4176, some w2219, none, none, none, none, none, none, none, some w115,
  some w35, some w2398, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w24024, none, some w3810, some w1760, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5217, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group53_pathWords44 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 508219267105, 0, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 508219267090, 0,
  662303045650, 728121033490, 0, 0, 0, 0, 0, 0, 508217624995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662299576165, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662255584615, 728017028455, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27793175585, 31763704193, 0,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27182929938, 31763704194,
  0, 40926266130, 43827755026, 0, 0, 0, 0, 0, 27181287843,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 41390995028, 43790136916, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41391589221, 43824285541, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390974038, 45501064278, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45501007207, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1985229186, 0, 2557891634, 2844222786, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2551334247, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group53_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901565264439, group53_pathWords44, 3, [1, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group53_pathWords44.checked 17901565264439 = true from checked_of_cells (cells := group53_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, some w443, none, none, none,
  some w26, some w2, none, some w600, some w1111, none, some w527, some w50, none, none, none, some w476,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, some w109,
  some w4846, none, some w19800, some w580, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w15689, none,
  none, none, none, none, none, none, none, some w39, some w7494, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, none, some w2598, none,
  some w18962, some w1037, none, none, none, some w51, some w15, some w1618, some w1270, none, some w124, some w88,
  none, none, none, none, none, some w755, some w8506, none, some w123, some w176, none, none,
  none, none, some w201, some w82, some w352, none, some w1116, some w920, none, none, none, none,
  none, some w146, some w86, none, some w1057, none, none, none, none, none, none, none,
  some w159, some w90, some w7957, some w1055, none, none, none, none, none, none, none, some w200,
  some w13127, some w7992, none, none, none, none, none, none, none, none, some w234, some w114,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1865, none, some w24799, none, none, none, none, none,
  none, none, none, none, some w3263
]
private def group53_pathWords45 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 444690797650, 508217039410, 0,
  662251595650, 728121033010, 0, 0, 0, 279800416675, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  508190892820, 0, 662269491220, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662269335670, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662272296295, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 0, 31761930801, 0,
  41391843201, 45507564081, 0, 0, 0, 18630613554, 23211909906, 27180702258, 32373937234,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 0, 27180304803,
  31761467811, 0, 40926265635, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 32373936724, 0, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 41391589221, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 41392018518, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390974311, 45501064551, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371350, 0, 2586935894, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586912103
]⟩

private def group53_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901565264527, group53_pathWords45, 3, [5, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group53_pathWords45.checked 17901565264527 = true from checked_of_cells (cells := group53_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w143, none, some w1561, some w11, none, none,
  none, some w2, none, none, none, none, some w1396, none, none, none, none, none,
  none, none, some w1528, none, none, some w0, none, none, none, none, some w7, some w109,
  none, none, some w8727, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w3322, some w1610, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w483, some w2598, none,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, none, some w11516, some w2026,
  none, none, none, some w522, none, some w2167, some w8506, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, none, some w2986, some w8600, none, none, none, none,
  none, some w146, some w21, none, some w1057, none, none, none, none, none, none, none,
  some w159, some w23, some w4176, some w2219, none, none, none, none, none, none, none, some w200,
  some w13127, some w7992, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w3263, some w12719, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2284
]
private def group53_pathWords46 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508218087985, 0, 662268372865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  662255920450, 0, 0, 0, 0, 0, 0, 0, 508217624995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 662255920420, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662255584615, 728017028455, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27181750833, 31761930801, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 41390995026, 43780629826, 0, 0, 0, 17807411619, 0, 27181287843,
  31761467811, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 0, 41390995028, 43780629796, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41391589221, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390974038, 45501064278, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390974311, 45501064551, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586912103, 2843813223,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737137545
]⟩

private def group53_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901565264535, group53_pathWords46, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group53_pathWords46.checked 17901565264535 = true from checked_of_cells (cells := group53_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, none, none, none,
  some w26, some w2, none, some w477, some w1111, none, some w527, some w50, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  some w3708, none, some w3724, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w4036, none,
  none, none, none, none, none, none, none, some w39, some w7494, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w2252, some w4341, none,
  some w1905, some w141, none, none, none, some w51, some w15, some w1618, some w851, none, some w11526, some w142,
  none, none, none, none, none, some w755, some w4781, none, some w123, some w93, none, none,
  none, none, some w201, some w82, some w11356, none, some w684, some w4824, none, none, none, none,
  none, some w239, some w86, none, some w1057, none, none, none, none, none, none, none,
  some w232, some w90, some w7957, some w1055, none, none, none, none, none, none, none, some w268,
  some w113, some w1389, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w14577, none, some w1615, some w14769, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5496, some w17928, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4127
]
private def group53_pathWords47 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 444690813970, 508217039410, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508209758740, 0, 662320939540, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662318426230, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662272296295, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27793175873, 31763109921, 0,
  41395058721, 45507564321, 0, 0, 0, 18630613554, 23211909906, 27180702258, 32373953554,
  0, 41395058706, 45507564306, 0, 0, 0, 0, 0, 27180304803,
  31763564963, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 31763109908, 0, 40926261780, 43845648916, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 41391589221, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41392018518, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1985194370, 0, 2557891346, 2740353042, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552313191, 2843817319,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2740195977
]⟩

private def group53_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901565264655, group53_pathWords47, 3, [1, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group53_pathWords47.checked 17901565264655 = true from checked_of_cells (cells := group53_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w143, none, some w1561, some w11, none, none,
  none, some w2, none, none, none, none, some w1396, none, none, none, none, none,
  none, none, some w1528, none, none, some w0, none, none, none, none, some w7, none,
  some w19540, none, some w19814, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w19810, none,
  none, none, none, none, none, none, none, some w6, some w3322, some w1610, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, none, none, some w281, none,
  some w1905, some w141, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2077, none, some w162, some w19112, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w35, some w1389, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4115,
  none, none, some w24019, none, some w772, some w3963, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, none, some w2432, some w5787,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5496, some w17928, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17798
]
private def group53_pathWords48 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 508218087985, 0, 662268372865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  662255920450, 0, 0, 0, 0, 0, 0, 0, 508217624995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508209758500, 0, 662320939300, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662318487670, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662255584615, 728017028455, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 0, 0, 32373953569, 0,
  41395058721, 45507564321, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 31763109924, 0, 40926261540, 43845648676, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41390589287, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1161467937, 0, 0, 1985194369,
  0, 2557891361, 2740353057, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 0, 2557891364, 2740353060, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552313191, 2843817319,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2740199817
]⟩

private def group53_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901565264663, group53_pathWords48, 2, [0, 3, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group53_pathWords48.checked 17901565264663 = true from checked_of_cells (cells := group53_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, some w443, none, none, none,
  some w26, some w2, some w698, none, some w1111, none, some w527, some w50, none, none, none, none,
  some w609, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  some w72, none, some w598, none, none, none, none, none, none, some w31, some w4638, none,
  some w19802, some w800, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w7494, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6092, some w2803, some w14, none, none, some w1067,
  none, some w1204, none, none, some w26094, some w51, some w15, some w1618, none, some w1273, some w124, some w88,
  none, none, none, some w12785, none, some w755, some w4781, none, some w123, some w5872, none, none,
  none, none, some w6101, some w82, some w5538, some w266, some w28740, some w1451, none, none, none, none,
  none, some w6900, some w86, none, some w1288, some w1359, none, none, none, none, none, none,
  some w232, some w90, some w7957, some w1055, none, none, none, none, none, none, none, some w268,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w28738, some w114,
  none, none, none, none, none, none, none, none, none, some w29236, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2204, none, some w4545, some w4130, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w17704, some w12720, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group53_pathWords49 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 508217039410, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 361086028195, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444690800965, 507487334725, 0, 662270607685, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662272296295, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15728796993, 18625370673, 23211909921, 0, 0, 36946732353,
  0, 43797407041, 0, 0, 15728723298, 18630613554, 23211909906, 27180702258, 0,
  36946658658, 40926265650, 45507564562, 0, 0, 0, 18624907683, 0, 27180304803,
  31763564963, 0, 40926265635, 45502321683, 0, 0, 0, 0, 23128023828,
  27793175060, 31717958420, 36946650708, 41391912980, 45507552020, 0, 0, 0, 0,
  0, 26450997573, 32373940549, 0, 40926064965, 45507551557, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41392018518, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41391903768, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43795169673, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371077, 0, 2557878597, 2843881797, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586935911, 2843816551,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group53_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901565266447, group53_pathWords49, 3, [4, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 44
  validPaths := (show group53_pathWords49.checked 17901565266447 = true from checked_of_cells (cells := group53_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w143, none, some w1561, some w11, none, none,
  none, some w2, none, none, none, none, some w1396, none, none, none, none, none,
  none, none, some w1528, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, some w598, none, none, none, none, none, none, some w4, none, none,
  some w9485, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w3322, some w1610, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2803, some w14, some w483, none, none,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, none, none, some w2026,
  none, none, none, some w12785, some w319, some w2167, some w248, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w266, some w9353, some w13238, none, none, none, none,
  none, some w87, some w21, none, some w1057, some w10320, none, none, none, none, none, none,
  some w96, some w23, some w4176, some w2219, none, none, none, none, none, none, none, some w115,
  some w35, some w2398, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  some w8382, none, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w7775, none, none, none, some w3381, none,
  none, none, none, none, none, none, none, none, some w14709
]
private def group53_pathWords50 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 508218087985, 0, 662268372865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  662255920450, 0, 0, 0, 0, 0, 0, 0, 508217624995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662255919685, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662255584615, 728017028455, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18625370673, 23211909921, 27181750833, 0, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 0, 43780629826, 0, 0, 0, 18624907683, 22588918179, 27181287843,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 41390994980, 45501064788, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41391589221, 43780629061, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390974038, 45501064278, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45501007207, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 1411947057, 0, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450709796, 0, 0, 0, 2586912340, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2586935877
]⟩

private def group53_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901565266455, group53_pathWords50, 3, [0, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group53_pathWords50.checked 17901565266455 = true from checked_of_cells (cells := group53_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, none, none, none,
  some w26, some w2, none, none, some w422, none, some w527, some w50, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  none, none, some w598, none, none, none, none, none, none, some w31, some w3304, none,
  some w3199, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w7494, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4134, some w130, some w1519, some w14, none, some w1503, none,
  none, some w5594, none, none, none, some w11266, some w15, some w1618, none, some w607, some w124, some w88,
  none, none, none, none, none, some w755, some w4781, none, some w123, some w93, none, none,
  none, none, some w5244, some w82, some w4340, none, some w4375, some w546, none, none, none, none,
  none, some w6107, some w86, none, some w564, some w5584, none, none, none, none, none, none,
  some w232, some w90, some w7957, some w1055, none, none, none, none, none, none, none, some w268,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w4374, some w114,
  none, none, none, none, none, none, none, none, none, some w3856, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2204, none, some w5498, some w4130, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2112, some w2873, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25180
]
private def group53_pathWords51 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 517983327250, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444690800965, 507789189445, 0, 662338806085, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662272296295, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10899121473, 15729124673, 18626549793, 23211909921, 0, 32373957953, 0,
  0, 45502129473, 0, 0, 0, 18626549778, 23211909906, 27180702258, 0,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 0, 0, 27180304803,
  31763564963, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23146889748,
  27793175060, 31736824340, 0, 41396175380, 45507555860, 0, 0, 0, 0,
  0, 26752852293, 32373940549, 0, 40926126405, 43863515461, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41392018518, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41396027688, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861152393, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371077, 0, 2557882693, 2843881797, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552317287, 2843874151,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2741322121
]⟩

private def group53_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901565268495, group53_pathWords51, 3, [4, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group53_pathWords51.checked 17901565268495 = true from checked_of_cells (cells := group53_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, none, some w1561, some w11, none, none,
  none, some w2, none, none, none, none, some w1396, none, none, none, none, none,
  none, none, some w1528, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w598, none, none, none, none, none, none, some w4, some w15571, none,
  some w15692, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w3322, some w1610, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w25771, none, some w1519, some w14, some w483, none, some w188,
  some w79, some w41, none, none, some w17, some w11266, some w15, none, some w254, none, none, some w29908,
  none, none, none, none, none, some w2167, some w248, none, some w16, some w92, none, none,
  none, none, some w18190, some w22, some w18421, none, some w18978, some w165, none, none, none, none,
  none, some w26631, some w21, none, some w160, some w15401, none, none, none, none, none, none,
  some w96, some w23, some w4176, some w2219, none, none, none, none, none, none, none, some w115,
  some w35, some w2398, none, none, none, none, none, none, none, none, some w28777, some w37,
  none, none, none, none, none, none, none, none, none, some w15400, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1139, none, some w4121, some w8458, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5217, some w2873, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2328
]
private def group53_pathWords52 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 0, 662268372865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  662255920450, 0, 0, 0, 0, 0, 0, 0, 508217624995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444690797125, 507789185605, 0, 662338802245, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662255584615, 728017028455, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754093953, 0, 18626549793, 23211909921, 27181750833, 0, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18626549778, 23211909906, 0, 32373957954,
  0, 0, 45501080898, 0, 0, 0, 0, 0, 27181287843,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23146889508,
  27793174820, 31736824100, 0, 41396175140, 45507555620, 0, 0, 0, 0,
  0, 26752848453, 32373936709, 0, 40926122565, 43863511621, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390974038, 45501064278, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45501007207, 0,
  0, 0, 0, 0, 0, 0, 0, 41396027928, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861156233, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333, 0, 2557882949, 2843816517, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2551334247, 2843874151,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2741322377
]⟩

private def group53_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901565268503, group53_pathWords52, 3, [4, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group53_pathWords52.checked 17901565268503 = true from checked_of_cells (cells := group53_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w143, none, some w1561, some w11, none, none,
  none, some w2, some w136, none, none, none, some w1396, none, none, none, none, none,
  none, none, some w1528, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w598, none, none, none, none, none, none, some w4, some w211, none,
  some w5910, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w3322, some w1610, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w483, some w3978, none,
  some w79, some w41, none, none, some w17, some w359, some w15, none, none, none, some w28724, some w2026,
  none, none, none, none, some w26453, some w2167, some w27175, none, some w16, some w445, none, none,
  none, none, some w73, some w22, none, none, some w2986, some w1009, none, none, none, none,
  none, some w87, some w21, some w871, some w18955, some w6173, none, none, none, none, none, none,
  some w321, some w23, some w4176, some w2219, none, none, none, none, none, none, none, some w376,
  some w28717, some w29907, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  some w5766, none, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w7775, none, none, none, some w24801, none,
  none, none, none, none, none, none, none, none, some w14709
]
private def group53_pathWords53 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 508218087985, 0, 662268372865,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  662255920450, 0, 0, 0, 0, 0, 0, 0, 508217624995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 662265427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662255584615, 728017028455, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27181750833, 31745153585, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 0,
  0, 41390995010, 43780629826, 0, 0, 0, 0, 23154756003, 27181287843,
  31744690595, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 41390995028, 43790136916, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650213, 41390995013, 43790136901, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 41390974038, 45501064278, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390974055, 45501064295, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 1416069681, 0, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450709796, 0, 0, 0, 2586937188, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2586935877
]⟩

private def group53_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901565272599, group53_pathWords53, 3, [0, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group53_pathWords53.checked 17901565272599 = true from checked_of_cells (cells := group53_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, some w143, none, some w1561, some w11, none, none,
  none, some w2, none, none, none, none, some w1396, none, none, none, none, some w10378,
  none, none, some w1528, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, some w19794, some w8756, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w7492, none,
  none, none, none, none, none, none, none, some w6, some w3322, some w1610, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w483, none, none,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, none, none, some w2026,
  none, none, none, some w1419, some w10130, some w2167, some w248, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w407, some w343, some w11609, none, none, none, none,
  none, some w87, some w21, some w284, some w7954, some w13239, none, none, none, none, none, none,
  some w96, some w23, some w4176, some w2219, none, none, none, none, none, none, none, some w115,
  some w35, some w2398, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w9123, none, some w612, none, none, none, none, none,
  none, none, none, none, some w5217
]
private def group53_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 508218087985, 0, 662268372865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  662255920450, 0, 0, 0, 0, 298082994595, 0, 0, 508217624995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 662255597140, 728017040980, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662255903830, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662255584615, 728017028455, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27181750833, 0, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 0, 43780629826, 0, 0, 0, 18630216099, 23205087651, 27181287843,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946736724, 41390601812, 45501019732, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 41390993989, 45501065061, 0, 0, 0,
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
  0, 0, 0, 0, 2014520406, 0, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2551334247
]⟩

private def group53_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901565329943, group53_pathWords54, 3, [5, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group53_pathWords54.checked 17901565329943 = true from checked_of_cells (cells := group53_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w2555, some w107, some w1561, some w11, none, none,
  none, some w2, none, none, none, none, some w1396, some w11777, none, none, none, none,
  none, none, some w1528, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w598, some w11776, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w11751, some w91,
  none, none, none, none, none, none, none, some w6, none, some w1610, none, none,
  none, none, none, none, none, none, some w11750, none, none, none, none, none,
  none, none, none, none, none, some w13464, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w4570, none, none,
  some w418, some w41, none, none, some w17, some w51, some w15, none, none, some w246, some w13088, some w2026,
  none, none, none, none, none, some w2167, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, some w13086, some w15477, none, none, none, none,
  none, some w87, some w21, none, some w11528, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w15403, none, none, none, none, none, none, none, some w115,
  some w35, some w2398, none, none, none, none, none, none, none, none, some w140, some w13190,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w9123, none, none, some w11223, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group53_pathWords55 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508217764225, 591152960545, 662268372865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  662255920450, 728017364290, 0, 0, 0, 0, 0, 0, 508217624995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662265427540, 728016057940, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662356173910, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728017028455, 0, 0,
  0, 0, 0, 0, 0, 0, 662354346520, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702064894345,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27181427073, 0, 0,
  41397146657, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36947060034, 40822596930, 43780629826, 0, 0, 0, 0, 0, 27181287843,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 40821290580, 45501085268, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41397260869, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 43880883286, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45501007207, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43879055896,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2014520406, 0, 0, 2843812950, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group53_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901561201175, group53_pathWords55, 3, [5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group53_pathWords55.checked 17901561201175 = true from checked_of_cells (cells := group53_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w930, some w84, some w143, none, some w1561, some w11, none, none,
  none, some w2, none, some w83, none, none, some w1396, none, none, none, none, none,
  some w19407, none, some w1528, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w598, none, none, none, none, none, none, some w4, none, some w127,
  some w32090, some w19951, none, none, none, none, none, none, some w5, none, some w8729, none,
  none, none, none, none, none, none, none, some w6, some w3322, some w1610, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w202, some w483, none, none,
  some w79, some w41, none, none, some w17, some w51, some w203, some w692, none, none, none, some w2026,
  none, none, none, none, some w2074, some w2167, some w248, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, some w2986, some w1009, none, none, none, none,
  none, some w87, some w21, some w1066, some w10292, some w29906, none, none, none, none, none, none,
  some w96, some w23, some w4176, some w2219, none, none, none, none, none, none, none, some w115,
  some w35, some w2398, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14709, some w8458, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1842
]
private def group53_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371316005425, 434991899425, 508218087985, 0, 662268372865,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  662255920450, 0, 0, 0, 0, 0, 371315542435, 0, 508217624995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 662255585125, 728017028965, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662265427030, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662255584615, 728017028455, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 22675039009, 27181750833, 0, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  0, 0, 43780629826, 0, 0, 0, 0, 23207250339, 27181287843,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 41390995028, 43790136916, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 41391589189, 45501007717, 0, 0, 0,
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
  0, 0, 0, 0, 0, 2586935877, 2843816517, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735884169
]⟩

private def group53_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901565526551, group53_pathWords56, 3, [4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group53_pathWords56.checked 17901565526551 = true from checked_of_cells (cells := group53_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2156, some w143, none, some w1561, some w11, none, none,
  none, some w2, none, none, none, none, some w1396, none, none, none, none, none,
  none, some w15559, some w1528, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, some w598, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w19793, some w15763,
  none, none, none, none, none, none, none, some w6, some w3322, some w1610, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w4339, none,
  some w79, some w41, none, none, some w17, some w273, some w15, some w303, none, none, some w18954, some w2026,
  none, none, none, none, none, some w2167, some w18413, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, some w2986, some w1009, none, none, none, none,
  none, some w87, some w21, none, some w1057, none, none, none, none, none, none, none,
  some w96, some w23, some w4176, some w2219, none, none, none, none, none, none, none, some w286,
  some w18953, some w15476, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612, some w11223, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4125
]
private def group53_pathWords57 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 443793578545, 508218087985, 0, 662268372865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  662255920450, 0, 0, 0, 0, 0, 0, 443793115555, 508217624995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662255584630, 728017028470, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662255584615, 728017028455, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 31476718129, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  0, 41390994754, 43780629826, 0, 0, 0, 0, 0, 27181287843,
  31476255139, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 41390995028, 43790136916, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41391589221, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390974038, 45501064278, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390974039, 45501064279, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830, 2843812950, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067913
]⟩

private def group53_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901565788695, group53_pathWords57, 3, [5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group53_pathWords57.checked 17901565788695 = true from checked_of_cells (cells := group53_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w529, none, none, some w38, some w11, none, none,
  some w26, some w2, some w285, some w600, none, none, some w354, some w50, none, none, none, some w476,
  none, none, none, none, none, some w0, none, none, none, none, some w27, some w109,
  none, none, some w2842, some w580, none, none, none, none, none, some w2997, none, none,
  none, none, none, none, none, none, none, none, some w3307, none, none, none,
  none, none, none, none, none, none, none, some w3309, none, some w15766, none, none,
  none, none, none, none, none, none, some w3321, none, none, none, none, none,
  none, none, none, none, none, some w3326, none, none, none, none, none, none,
  none, none, none, none, none, some w226, none, some w139, none, none, none, none,
  some w1727, some w283, none, none, none, some w51, none, none, none, none, some w124, some w771,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1116, some w3294, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, some w1812, none, some w295,
  none, none, none, none, some w193, some w3964, none, none, none, some w1498, none, none,
  none, none, some w398, some w6872, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w3132, some w2662,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2284
]
private def group53_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690801985, 0, 0, 662372242465,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 444690797650, 0, 0,
  662372242450, 728121033010, 0, 0, 0, 279800416675, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 444690797140,
  0, 0, 662372241940, 728121025300, 0, 0, 0, 0, 0,
  444690797605, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982995030, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146526055, 0, 728048608615, 0, 0,
  0, 0, 0, 0, 0, 0, 662251394680, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700417664905,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 0, 18630613553, 0, 0, 0, 0,
  41398265121, 43896951841, 0, 0, 0, 18630613554, 0, 0, 0,
  0, 40926265650, 43896951826, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 40926257940, 43896951316, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609646641, 0, 1164411681, 0, 0, 0,
  0, 2557891617, 2743559457, 0, 0, 0, 1164411666, 0, 0,
  0, 0, 2557891602, 2743559490, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891092, 2743559460, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737137545
]⟩

private def group53_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567361695, group53_pathWords58, 2, [0, 1, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group53_pathWords58.checked 17901567361695 = true from checked_of_cells (cells := group53_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w2683, none, some w3, none, some w989, none, none, none, some w13, none, none,
  some w26, some w2, some w824, some w600, none, none, some w354, some w12, none, none, none, some w476,
  none, none, none, none, none, some w56, none, none, none, none, some w27, some w109,
  none, none, some w2842, some w580, none, none, none, none, none, some w2307, none, none,
  none, none, none, none, none, none, none, none, some w2456, none, none, none,
  none, none, none, none, none, none, none, some w2458, none, some w15768, none, none,
  none, none, none, none, none, none, some w2465, none, none, none, none, none,
  none, none, none, none, none, some w2470, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, none, some w1644, none,
  some w80, some w1037, none, none, none, some w51, some w15, some w1845, some w1270, none, some w85, some w771,
  none, none, none, none, none, none, none, none, some w123, some w176, none, none,
  none, none, some w201, some w82, some w352, none, some w1116, some w3294, none, none, none, none,
  none, some w146, some w7357, none, none, none, none, none, none, none, none, none,
  some w159, some w7928, none, some w19283, none, none, none, none, none, none, none, some w200,
  some w18854, some w1184, none, none, none, none, none, none, none, none, some w234, some w7977,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1498, none, none,
  none, none, some w398, some w7298, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w3132, some w9185,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2284
]
private def group53_pathWords59 : PathTable 10 := ⟨#[
  0, 160650863425, 0, 298089816865, 0, 444690810145, 0, 0, 0,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 444690797650, 0, 0,
  662372242450, 728121033490, 0, 0, 0, 279800416675, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  0, 0, 662372241940, 728121025300, 0, 0, 0, 0, 0,
  444690809125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983179350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591149475175, 0, 728051557735, 0, 0,
  0, 0, 0, 0, 0, 0, 662298580600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701172639625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 0, 32373949729, 0,
  40926266145, 45507564081, 0, 0, 0, 18630613554, 23211909906, 27793175570, 32373937234,
  0, 40926266130, 43896951826, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265635, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 32373936724, 0, 40926257940, 43896951316, 0, 0, 0, 0,
  0, 27793174821, 32373948709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946842198, 0, 45503222358, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40856790375, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43823289976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164411666, 0, 0,
  0, 0, 2557891602, 2843939922, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891092, 2843939412, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737137545
]⟩

private def group53_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567361711, group53_pathWords59, 3, [1, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group53_pathWords59.checked 17901567361711 = true from checked_of_cells (cells := group53_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w989, none, none, some w38, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, none, none, some w1113, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w448, some w1644, none,
  some w80, some w283, none, none, some w17, some w51, some w15, some w1763, none, none, some w85, some w204,
  none, none, none, some w522, none, none, none, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, none, some w1555, some w2175, none, none, none, none,
  none, some w146, some w21, none, none, none, none, none, none, none, none, none,
  some w159, some w23, none, some w192, none, none, none, none, none, none, none, some w200,
  some w170, some w1184, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, some w1812, none, some w295,
  none, none, none, none, none, some w7833, none, none, none, some w1498, none, none,
  none, none, none, some w6872, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2662
]
private def group53_pathWords60 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690810145, 0, 0, 662372242465,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 0, 728121024820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27793175585, 32373949729, 0,
  40926266145, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 27793175634, 0,
  0, 40926266130, 45507564594, 0, 0, 0, 17807411619, 0, 0,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 0, 41398265124, 45507564084, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40853718375, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609646641, 0, 1164411681, 0, 0, 0,
  0, 0, 2843952417, 0, 0, 0, 1164411666, 0, 0,
  0, 0, 0, 2743559490, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2743559460
]⟩

private def group53_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567361719, group53_pathWords60, 3, [0, 1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group53_pathWords60.checked 17901567361719 = true from checked_of_cells (cells := group53_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, none, none, some w38, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w2832,
  none, none, some w3884, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w4576, some w1690, none,
  some w1727, some w283, none, none, some w436, some w51, some w15, some w3274, some w1413, none, some w2817, some w1132,
  none, none, none, some w522, none, none, none, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w6921, none, some w1225, some w4178, none, none, none, none,
  none, some w400, some w21, none, none, none, none, none, none, none, none, none,
  some w479, some w23, none, some w192, none, none, none, none, none, none, none, some w662,
  some w170, some w3175, none, none, none, none, none, none, none, none, some w711, some w37,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w193, some w3964, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2431, some w17936,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w3961
]
private def group53_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 0, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797860,
  0, 0, 662372241700, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27793175121, 32373941329, 0,
  41398265121, 43896951841, 0, 0, 15729124626, 18630613554, 23211909906, 27793174866, 32373937474,
  0, 41398265106, 45507563826, 0, 0, 0, 17807411619, 0, 0,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373937444, 0, 40926253860, 43896951076, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 40853718375, 45503092071, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891617, 2743559457, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557890852, 2843940132, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736088969
]⟩

private def group53_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567361751, group53_pathWords61, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group53_pathWords61.checked 17901567361751 = true from checked_of_cells (cells := group53_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w634, none, some w38, some w11, none, none,
  some w26, some w2, some w285, none, some w793, none, some w354, some w50, none, none, none, none,
  some w609, none, none, none, none, some w0, none, none, none, none, some w27, none,
  some w72, none, none, none, none, none, none, none, none, some w31, some w6991, none,
  some w3091, some w800, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w7845, some w1310, some w14, some w1249, none, some w1067,
  some w79, some w283, none, none, some w17, some w51, some w15, some w1035, none, some w1273, some w124, some w771,
  none, none, none, some w1173, some w319, none, none, none, some w16, some w7434, none, none,
  none, none, some w201, some w82, some w582, some w266, some w4818, some w1451, none, none, none, none,
  none, some w239, some w86, some w9312, some w1288, some w5042, none, none, none, none, none, none,
  some w7355, some w90, none, some w679, none, none, none, none, none, none, none, some w7926,
  some w657, some w19281, none, none, none, none, none, none, none, none, some w9351, some w114,
  none, none, none, none, none, none, none, none, none, some w9375, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, none,
  none, none, none, some w6872, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2069
]
private def group53_pathWords62 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983069505, 0, 662372242465,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 517982995810, 0,
  662372242450, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517982995045, 0, 662372229445, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729123905, 17825307185, 23211909921, 27793175105, 0, 36946732353,
  40926265905, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 27793174850, 0,
  36946658658, 40926265650, 43896951826, 0, 0, 0, 17488644515, 22588918179, 0,
  0, 0, 40926265875, 45507552275, 0, 0, 0, 0, 23211909908,
  27793175060, 32373941844, 36946650708, 41398264340, 45507552020, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946657893, 40926064965, 43896938821, 0, 0, 0,
  0, 0, 0, 32373937190, 36946711638, 0, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946657895, 40854701415, 45503038055, 0,
  0, 0, 0, 0, 0, 0, 0, 41390712440, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776108425, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 0,
  0, 0, 0, 2743559490, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2843943237
]⟩

private def group53_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567363615, group53_pathWords62, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group53_pathWords62.checked 17901567363615 = true from checked_of_cells (cells := group53_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group53_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, none, none, none, none,
  some w26, some w2, some w698, none, some w793, none, some w354, some w50, none, none, none, some w1360,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, some w344,
  some w4026, none, some w15696, some w5382, none, none, none, none, none, some w31, none, none,
  some w3091, some w800, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w51, some w15, none, none, none, some w2817, some w771,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w201, none, none, none, some w4818, some w1451, none, none, none, none,
  none, none, none, none, some w7408, some w2304, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1498, some w829, none,
  none, none, some w398, some w6871, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w5485, none, none, none, some w14695, some w17811,
  none, none, none, none, none, none, none, none, some w14696, some w17812, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group53_pathWords63 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 0,
  662372242450, 728121033010, 0, 0, 0, 296661518755, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  517983069460, 0, 662372229460, 728120832340, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662372229445, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18630613554, 23211909906, 0, 0,
  0, 41398265106, 43896951826, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909908,
  0, 0, 0, 41398264340, 45507552020, 0, 0, 0, 0,
  0, 0, 0, 0, 41398264341, 45507552021, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164411666, 1450744370, 0,
  0, 0, 2557891602, 2743559442, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450717716, 0, 0, 0, 2557879060, 2743558676, 0, 0, 0,
  0, 0, 0, 0, 0, 2557879061, 2743558677, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group53_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567363663, group53_pathWords63, 2, [1, 3, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group53_pathWords63.checked 17901567363663 = true from checked_of_cells (cells := group53_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch5 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group53_seed0, group53_seed1, group53_seed2, group53_seed3, group53_seed4, group53_seed5, group53_seed6, group53_seed7, group53_seed8, group53_seed9, group53_seed10, group53_seed11, group53_seed12, group53_seed13, group53_seed14, group53_seed15, group53_seed16, group53_seed17, group53_seed18, group53_seed19, group53_seed20, group53_seed21, group53_seed22, group53_seed23, group53_seed24, group53_seed25, group53_seed26, group53_seed27, group53_seed28, group53_seed29, group53_seed30, group53_seed31, group53_seed32, group53_seed33, group53_seed34, group53_seed35, group53_seed36, group53_seed37, group53_seed38, group53_seed39, group53_seed40, group53_seed41, group53_seed42, group53_seed43, group53_seed44, group53_seed45, group53_seed46, group53_seed47, group53_seed48, group53_seed49, group53_seed50, group53_seed51, group53_seed52, group53_seed53, group53_seed54, group53_seed55, group53_seed56, group53_seed57, group53_seed58, group53_seed59, group53_seed60, group53_seed61, group53_seed62, group53_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end
