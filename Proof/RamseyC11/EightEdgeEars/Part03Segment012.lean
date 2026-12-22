module
import all RamseyC11.EightEdgeEars.Part01
import all RamseyC11.CliqueEarChecking

import all RamseyC11.EightEdgeEars.Part03Segment011


section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group23_pathCells0 : List (Option (WordWitness 10)) := [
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
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, none, some w1537, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1595
]
private def group23_pathWords0 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 0, 2841985825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2721339000
]⟩

private def group23_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18047587926567, group23_pathWords0, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group23_pathWords0.checked 18047587926567 = true from checked_of_cells (cells := group23_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w4835, none, some w11660, none, some w31338, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, some w322, none, some w1732, none, none, none, none, none, none, some w77, some w490,
  none, some w3193, none, some w32349, none, none, none, none, none, some w66, none, some w416,
  none, some w5911, none, none, none, none, none, none, some w74, some w6999, none, some w32346,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, some w32345, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w264, some w168, none, some w1520, none, some w29070, none, none, none, none,
  none, some w752, none, some w4792, none, some w15371, none, none, none, none, none, none,
  none, some w174, none, some w11544, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w161,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4965, some w1841, none, some w7266, none, some w3139,
  none, none, none, none, none, some w5486, none, some w14640, none, some w17734, none, none,
  none, none, none, none, none, some w6406, none, some w12742, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17913
]
private def group23_pathWords1 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 289213553185, 0, 434672015905, 0, 580950333985, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  580985135635, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  0, 581592814420, 0, 696109144180, 0, 0, 0, 0, 0,
  444690731845, 0, 581592814405, 0, 696108157285, 0, 0, 0, 0,
  0, 0, 517981942870, 591129695350, 0, 696109004950, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696109004440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36349550900, 0, 43542550644, 0, 0, 0, 0,
  0, 27793170741, 0, 36349550901, 0, 43541563749, 0, 0, 0,
  0, 0, 0, 0, 36945605718, 0, 43506759830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452941620, 1737073204, 0, 2271846964, 0, 2844222772, 0, 0, 0,
  0, 0, 1737073205, 0, 2271846965, 0, 2719172453, 0, 0,
  0, 0, 0, 0, 0, 2309100374, 0, 2844214102, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2841982072
]⟩

private def group23_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17772710216487, group23_pathWords1, 2, [3, 4, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group23_pathWords1.checked 17772710216487 = true from checked_of_cells (cells := group23_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, none, some w994, none, some w6558, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, some w322, none, some w1732, none, none, none, none, none, none, some w77, none,
  none, some w426, none, some w4863, none, none, none, none, none, some w66, none, some w416,
  none, some w5911, none, none, none, none, none, none, some w74, some w3435, none, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, some w32355, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w25901, some w25989, some w2208, some w8481, some w2251, some w902, some w13022,
  some w80, some w13235, none, none, some w183, some w2246, some w8480, some w1725, some w917, some w13021, some w85, some w13234,
  none, none, none, some w158, some w9217, some w1789, some w9248, some w11403, none, none, none, none,
  none, none, some w264, some w168, some w7880, some w1520, some w1226, some w7411, none, none, none, none,
  none, some w308, some w1480, some w2755, some w2299, some w6953, none, none, none, none, none, none,
  some w336, some w174, some w8579, some w11544, none, none, none, none, none, none, none, some w385,
  some w167, some w2763, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w29000, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4965, none, none, some w7266, none, some w9155,
  none, none, none, none, none, none, none, some w2111, none, some w17734, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w10089
]
private def group23_pathWords2 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 434923674145, 0, 580698675745, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  580985135635, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591129704020, 0, 696111371860, 0, 0, 0, 0, 0,
  444690731845, 0, 581592814405, 0, 696108157285, 0, 0, 0, 0,
  0, 0, 517981942870, 591129703510, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696111093400, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11431921457, 14836734497, 18632700705, 23245308705, 27186993697, 32369885985, 36881855265,
  40926266145, 45471789857, 0, 0, 14049315234, 18632700690, 23245308690, 27182729634, 32369885970,
  36881855250, 40926266130, 45471789842, 0, 0, 0, 18630613539, 22672941587, 27186993699,
  31229321747, 36311570979, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 30889645652, 36349550900, 41373890132, 43544778324, 0, 0, 0, 0,
  0, 27793171269, 31837000517, 36349551429, 41373878117, 43506960741, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373889622, 43506759830, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43541424519, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506943337, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452941620, 0, 0, 2271846964, 0, 2719184468, 0, 0, 0,
  0, 0, 0, 0, 2309100357, 0, 2719172453, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2841985912
]⟩

private def group23_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17772710347303, group23_pathWords2, 3, [3, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group23_pathWords2.checked 17772710347303 = true from checked_of_cells (cells := group23_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, some w11638, none, some w11690, none, some w228, some w50, none, none, none, some w25,
  some w13284, none, some w13344, none, some w227, some w56, none, none, none, none, some w27, some w344,
  some w15594, some w5898, some w598, none, none, none, none, none, none, some w31, none, some w846,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, none,
  none, none, none, none, some w436, some w14902, some w15, some w1618, some w1846, some w11396, some w124, some w88,
  none, none, none, some w18076, some w111, some w2287, some w1817, some w12964, some w123, some w93, none, none,
  none, none, some w563, some w82, some w12919, some w1272, some w2449, some w1009, none, none, none, none,
  none, some w400, some w1402, some w5015, some w1057, none, none, none, none, none, none, none,
  some w479, some w90, none, none, none, none, none, none, none, none, none, some w662,
  some w113, some w7419, none, none, none, none, none, none, none, none, some w711, some w114,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4534, none, none, some w6056, none,
  none, none, none, none, none, none, none, none, some w5488
]
private def group23_pathWords3 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361187678770, 0, 515737295410, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361187678755, 0, 515737295395,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  515717633620, 581592883540, 662265427540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 15729124626, 17590295090, 23211909906, 27180702258, 32369885490,
  34700958258, 40926265650, 45507564562, 0, 0, 0, 17590295075, 23211909651, 27180702243,
  32369885475, 34700958243, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 31837069652, 36349555220, 41374217812, 43790136916, 0, 0, 0, 0,
  0, 27793175061, 31837069637, 36349555221, 41391589221, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 43789937031, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164550675, 0,
  0, 2023117843, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1989816852
]⟩

private def group23_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18047589958223, group23_pathWords3, 3, [2, 3, 6]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group23_pathWords3.checked 18047589958223 = true from checked_of_cells (cells := group23_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w4629, none, some w646, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w2771, some w1039, some w215, some w6229, none, none, none, none, none, some w4, none, some w68,
  none, some w194, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w1318, some w14, some w2747, some w12927, some w2809,
  some w1727, some w283, none, none, some w17, some w51, some w15, none, some w4152, none, some w267, none,
  none, none, none, some w158, some w111, none, some w297, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w12928, some w503, some w1555, some w2902, none, none, none, none,
  none, some w146, some w2497, some w1819, some w2503, some w9400, none, none, none, none, none, none,
  some w159, some w23, none, some w192, none, none, none, none, none, none, none, some w200,
  some w170, some w1184, none, none, none, none, none, none, none, none, some w234, some w2257,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w193, some w3518, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w10028, some w9180,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2530
]
private def group23_pathWords4 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361491757105, 0, 516379005985, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  516220950100, 581592879700, 661982312020, 727586116180, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 727586116165, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630588961, 23211909921, 27181881393, 32273687841, 35342668833,
  41398265121, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32273687874,
  0, 41398265154, 0, 0, 0, 0, 18630613539, 23211909651, 0,
  32369885715, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32273687844, 36349554980, 41398265124, 45474132260, 0, 0, 0, 0,
  0, 27793174821, 31834968645, 36349554981, 40391348805, 45474132261, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40853718375, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45471768888,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891617, 2842133281, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2524459300, 2842133284, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883625
]⟩

private def group23_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18047596249751, group23_pathWords4, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group23_pathWords4.checked 18047596249751 = true from checked_of_cells (cells := group23_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w30209, some w4188, none, some w8033, none, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  some w2771, some w3193, some w215, none, none, none, none, none, none, some w66, none, some w416,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w14908, some w26350, some w1761, some w902, some w10200,
  some w80, some w141, none, none, some w183, some w26161, some w9215, none, some w917, none, some w85, some w142,
  none, none, none, some w158, some w111, none, none, none, none, none, none, none,
  none, none, some w264, some w168, some w7887, some w1520, some w1587, some w1130, none, none, none, none,
  none, some w752, some w1480, some w4792, some w1160, none, none, none, none, none, none, none,
  some w862, some w174, none, none, none, none, none, none, none, none, none, some w1053,
  some w167, some w6506, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, some w4313, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3512
]
private def group23_pathWords5 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 297300040225, 361724549665, 0, 516274166305, 0, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  516220950100, 581592814420, 661982312020, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 581592814405, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18127165985, 22422133281, 27182799393, 32369885985, 35237829153,
  40926266145, 45507564321, 0, 0, 14049315234, 18581252514, 22607784354, 0, 32369885970,
  0, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 31837000532, 36349550900, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 27793170741, 31837000517, 36349550901, 41373894501, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 43506821511, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 2023117601,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1989812532
]⟩

private def group23_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17772718342951, group23_pathWords5, 3, [0, 3, 6]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group23_pathWords5.checked 17772718342951 = true from checked_of_cells (cells := group23_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w4629, some w182, some w646, some w2911, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w2771, some w97, some w215, some w814, none, none, none, none, none, some w4, none, some w68,
  none, some w194, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1318, some w14, some w2747, some w1297, some w2809,
  some w79, some w283, none, none, some w17, some w51, some w15, none, some w4152, none, some w267, none,
  none, none, none, some w2743, some w111, some w277, some w297, some w5824, some w16, some w92, none, none,
  none, none, some w73, some w22, some w18403, some w503, some w1766, some w2902, none, none, none, none,
  none, some w87, some w2497, some w1188, some w2503, some w3860, none, none, none, none, none, none,
  some w96, some w23, some w1423, some w192, none, none, none, none, none, none, none, some w27557,
  some w170, some w29371, none, none, none, none, none, none, none, none, some w140, some w2257,
  none, none, none, none, none, none, none, none, none, some w19124, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w193, some w3518, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w10028, some w9180,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2530
]
private def group23_pathWords6 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361491757105, 434906896945, 516379005985, 580430240305, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  516220950100, 591146415700, 661982312020, 728048498260, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 727586116165, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630588961, 23211909921, 27181881393, 32369885745, 35342668833,
  40926265905, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32273687874,
  0, 41398265154, 0, 0, 0, 0, 18632700435, 23211909651, 27181681059,
  32369885715, 36276890019, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 30622127700, 36349554980, 40853730900, 45474132260, 0, 0, 0, 0,
  0, 27793175109, 31834968645, 36349555269, 40391348805, 45474132549, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41398248534, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 35342668839, 40853718375, 43899048999, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45471768888,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896685929, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891617, 2842133281, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2524459300, 2842133284, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883625
]⟩

private def group23_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18047596315159, group23_pathWords6, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group23_pathWords6.checked 18047596315159 = true from checked_of_cells (cells := group23_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells7 : List (Option (WordWitness 10)) := [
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
  none, none, some w14603, none, none, some w1537, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3512, none, none, some w9155,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2588
]
private def group23_pathWords7 : PathTable 10 := ⟨#[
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
  0, 0, 2841985825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1989812532, 0, 0, 2719184468, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2719171943
]⟩

private def group23_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17772718473767, group23_pathWords7, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group23_pathWords7.checked 17772718473767 = true from checked_of_cells (cells := group23_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w469, none, none, none, none, none, none, none, none,
  some w26, some w468, some w730, none, some w31035, none, some w228, some w50, none, none, none, some w1436,
  some w1589, none, some w31034, none, some w227, some w56, none, none, none, none, some w5604, none,
  some w5614, none, some w8073, none, none, none, none, none, none, some w31, none, some w846,
  none, none, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, none, some w6584, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w5913, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w11279, some w2385, none, some w2974, none,
  none, none, none, none, none, some w3523, some w2384, some w8482, some w2973, some w27580, some w124, some w88,
  none, none, none, some w10120, some w7861, some w11308, some w7888, some w27579, some w123, some w93, none, none,
  none, none, some w12839, some w986, some w12929, some w6474, some w11500, some w13177, none, none, none, none,
  none, some w675, some w1402, some w5555, some w11517, none, none, none, none, none, none, none,
  some w725, some w90, some w4811, some w2081, none, none, none, none, none, none, none, some w781,
  some w113, some w15368, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w13162, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4534, none, none, some w6056, none,
  none, none, none, none, none, none, none, none, some w5488
]
private def group23_pathWords8 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298624590625, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298624590610, 361154255410, 0, 516806842930, 0,
  654820250530, 728121033010, 0, 0, 0, 298624590355, 361154255395, 0, 516806842915,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 379946938900, 0,
  516849021460, 0, 662265296980, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637874535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637874025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18664036897, 23746683681, 0, 32303063841, 0,
  0, 0, 0, 0, 0, 18664036914, 23746683666, 26111154738, 32303063826,
  35770505778, 40926265650, 45507564562, 0, 0, 0, 18664036899, 23746683411, 26111154723,
  32303063571, 35770505763, 40926265635, 45507564563, 0, 0, 0, 0, 23746683412,
  27256304148, 32303063572, 35812684308, 41374087252, 43790006356, 0, 0, 0, 0,
  0, 27793170757, 31837069637, 36349550917, 41391581061, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 41373948022, 43789867126, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43507878247, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507877737, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164550675, 0,
  0, 2023117843, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1989816852
]⟩

private def group23_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18047621416463, group23_pathWords8, 3, [2, 3, 6]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group23_pathWords8.checked 18047621416463 = true from checked_of_cells (cells := group23_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w24, some w3698, some w469, none, some w8017, some w603, some w6558, some w110, some w13, none, none,
  none, some w468, none, none, none, none, none, some w12, none, none, none, some w1436,
  none, none, none, none, none, none, none, none, none, none, some w1630, some w30787,
  some w1634, some w426, none, some w4863, none, none, none, none, none, some w66, none, some w416,
  none, none, none, none, none, none, none, none, some w74, none, some w812, none,
  none, none, none, none, none, none, none, some w81, none, some w3092, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w2468, none, none, none, none, none, none,
  none, none, none, none, none, some w6883, some w26000, some w14924, some w2385, some w3830, some w902, some w526,
  some w80, some w2153, none, none, some w11250, some w14923, some w2384, some w9231, some w917, some w9283, some w85, some w2173,
  none, none, none, some w10120, some w7861, none, some w7888, none, none, none, none, none,
  none, none, some w12840, some w1571, some w12930, some w11400, some w1226, some w7411, none, none, none, none,
  none, some w308, some w1480, some w2755, none, some w6953, none, none, none, none, none, none,
  some w336, some w174, some w7949, some w1793, none, none, none, none, none, none, none, some w27606,
  some w167, some w19053, none, none, none, none, none, none, none, none, some w6943, some w161,
  none, none, none, none, none, none, none, none, none, some w29004, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, some w3130, none, none, some w1537, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3512, none, none, some w17946,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2588
]
private def group23_pathWords9 : PathTable 10 := ⟨#[
  0, 182946518065, 224822467105, 298624590625, 0, 443259853345, 517918177825, 580698675745, 654820260385,
  728121033505, 0, 0, 0, 298624590610, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298624590355, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 379946934580, 453690751060,
  516849017140, 591129704020, 0, 696111371860, 0, 0, 0, 0, 0,
  444690731845, 0, 581592814405, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108026215, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108025705,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434026801, 14903843361, 18666124065, 23746683681, 27788589601, 32369885985, 36344969761,
  40926266145, 45505475361, 0, 0, 14051404194, 18666124050, 23746683666, 27703740834, 32369885970,
  36293667234, 40926266130, 45505475346, 0, 0, 0, 18664036899, 23746683411, 0,
  32303063571, 0, 0, 0, 0, 0, 0, 0, 23746683444,
  27256299828, 32303063604, 35812679988, 41373890132, 43544778324, 0, 0, 0, 0,
  0, 27793171269, 31837000517, 36349551429, 0, 43506960741, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373890646, 43506751606, 0, 0,
  0, 0, 0, 0, 0, 35812679991, 41373877607, 43541432679, 0,
  0, 0, 0, 0, 0, 0, 0, 41373890136, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506959721, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 1985231393,
  0, 0, 2841985825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1989812532, 0, 0, 2844092212, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2719171943
]⟩

private def group23_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18047621546535, group23_pathWords9, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 40
  validPaths := (show group23_pathWords9.checked 18047621546535 = true from checked_of_cells (cells := group23_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w469, none, none, none, none, none, none, none, none,
  some w26, some w468, some w11638, none, some w11690, none, some w228, some w50, none, none, none, some w1436,
  some w13284, none, some w13344, none, some w227, some w56, none, none, none, none, some w5604, none,
  some w5614, none, some w598, none, none, none, none, none, none, some w31, none, some w846,
  none, none, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, none, some w6584, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w5913, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w11279, some w2385, none, some w2974, none,
  none, none, none, none, none, some w26120, some w2384, some w1618, some w2973, some w11396, some w124, some w88,
  none, none, none, some w26119, some w7861, some w2287, some w7888, some w12964, some w123, some w93, none, none,
  none, none, some w12839, some w986, some w12929, some w6474, some w2449, some w1009, none, none, none, none,
  none, some w675, some w1402, some w5555, some w1057, none, none, none, none, none, none, none,
  some w725, some w90, some w4811, some w2081, none, none, none, none, none, none, none, some w781,
  some w113, some w15368, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w13162, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4534, none, none, some w6056, none,
  none, none, none, none, none, none, none, none, some w5488
]
private def group23_pathWords10 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298624590625, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298624590610, 361187678770, 0, 515737295410, 0,
  654820250530, 728121033010, 0, 0, 0, 298624590355, 361187678755, 0, 515737295395,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 379946938900, 0,
  516849021460, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637874535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637874025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18664036897, 23746683681, 0, 32303063841, 0,
  0, 0, 0, 0, 0, 17588197938, 23746683666, 27180702258, 32303063826,
  34700958258, 40926265650, 45507564562, 0, 0, 0, 17588197923, 23746683411, 27180702243,
  32303063571, 34700958243, 40926265635, 45507564563, 0, 0, 0, 0, 23746683412,
  27256304148, 32303063572, 35812684308, 41374217812, 43790136916, 0, 0, 0, 0,
  0, 27793170757, 31837069637, 36349550917, 41391589221, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 41373948022, 43789867126, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43507878247, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507877737, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164550675, 0,
  0, 2023117843, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1989816852
]⟩

private def group23_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18047623512591, group23_pathWords10, 3, [2, 3, 6]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group23_pathWords10.checked 18047623512591 = true from checked_of_cells (cells := group23_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w24, some w1, some w3, some w78, none, some w603, none, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w2087, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1844, some w489, some w342, some w14, some w448, some w902, some w4355,
  some w80, some w1334, none, none, some w17, some w349, some w15, none, some w917, none, some w85, some w1358,
  none, none, none, some w1431, some w111, none, some w297, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w3665, some w503, none, none, none, none, none, none,
  none, some w671, some w532, some w4587, none, none, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1640, none, some w1499, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4540
]
private def group23_pathWords11 : PathTable 10 := ⟨#[
  0, 182946518065, 251665994785, 298089816865, 371390559265, 0, 517918177825, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517168370245, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434087473, 15729054753, 18631729953, 23211909921, 27793175585, 32369885985, 36349555745,
  40926266145, 45506446113, 0, 0, 15729124674, 18631729938, 23211909906, 0, 32369885970,
  0, 40926266130, 45506446098, 0, 0, 0, 18631729683, 23211909651, 0,
  32369885715, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 32323023140, 36349554980, 0, 0, 0, 0, 0, 0,
  0, 28078969413, 31837065797, 36132033093, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1451860769, 0, 2019902241,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1989816901
]⟩

private def group23_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18047654969911, group23_pathWords11, 3, [0, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group23_pathWords11.checked 18047654969911 = true from checked_of_cells (cells := group23_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, none, some w603, none, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  some w15599, some w3193, none, none, none, none, none, none, none, some w66, some w6990, some w416,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1716, some w799, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1844, some w2116, some w342, some w14, none, some w902, some w526,
  some w80, some w1334, none, none, some w183, some w349, some w15, none, some w917, none, some w85, some w1358,
  none, none, none, some w1431, some w111, none, none, none, none, none, none, none,
  none, none, some w1968, some w168, some w8512, some w1520, none, none, none, none, none, none,
  none, some w752, some w15104, some w4792, none, none, none, none, none, none, none, none,
  some w862, some w174, none, none, none, none, none, none, none, none, none, some w1053,
  some w167, some w2548, none, none, none, none, none, none, none, none, some w1904, some w161,
  none, none, none, none, none, none, none, none, none, some w1998, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4965, none, some w3512, some w14622, none, none,
  none, none, none, none, none, none, some w12543, some w17504, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w14662
]
private def group23_pathWords12 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 0, 517918177825, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  517168304980, 581592814420, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517168304965, 581592814405, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982041735, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434087473, 14049384993, 18631729953, 23211909921, 0, 32369885985, 36344969761,
  40926266145, 45506446113, 0, 0, 14049315234, 18631729938, 23211909906, 0, 32369885970,
  0, 40926266130, 45506446098, 0, 0, 0, 18631729683, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23229767988,
  27793170740, 32323019060, 36349550900, 0, 0, 0, 0, 0, 0,
  0, 27793170741, 32323019061, 36349550901, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 43506751111, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877608, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751113, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452941620, 0, 1989812532, 2258247988, 0, 0, 0, 0, 0,
  0, 0, 0, 1989812533, 2258247989, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309109095
]⟩

private def group23_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18047654970151, group23_pathWords12, 3, [3, 4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group23_pathWords12.checked 18047654970151 = true from checked_of_cells (cells := group23_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w704, none, some w603, none, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w265, none, none, none, none, none, none, none, none, some w66, some w6990, some w416,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1716, some w799, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1844, some w2116, some w342, some w14, none, some w902, some w526,
  some w80, some w1334, none, none, some w183, some w349, some w15, none, some w917, none, some w85, some w1358,
  none, none, none, some w1431, some w111, none, none, none, none, none, none, none,
  none, none, some w1968, some w168, some w8512, some w1520, none, none, none, none, none, none,
  none, some w2332, some w1480, some w10203, none, none, none, none, none, none, none, none,
  some w336, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, some w2548, none, none, none, none, none, none, none, none, some w1904, some w161,
  none, none, none, none, none, none, none, none, none, some w1998, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  some w1640, none, some w1499, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4965, none, some w3512, none, none, none,
  none, none, none, none, none, none, some w11105
]
private def group23_pathWords13 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361691126305, 0, 517918177825, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517168304965, 581592814405, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982041735, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434087473, 14049384993, 18631729953, 23211909921, 0, 32369885985, 36344969761,
  40926266145, 45506446113, 0, 0, 14049315234, 18631729938, 23211909906, 0, 32369885970,
  0, 40926266130, 45506446098, 0, 0, 0, 18631729683, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23229767988,
  27793170740, 32323019060, 36349550900, 0, 0, 0, 0, 0, 0,
  0, 28078904133, 31837000517, 36131967813, 0, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43506751111, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877608, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751113, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 1451860769, 0, 2019902241,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452941620, 0, 1989812532, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1989813061
]⟩

private def group23_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18047654973991, group23_pathWords13, 3, [0, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group23_pathWords13.checked 18047654973991 = true from checked_of_cells (cells := group23_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w137, none, some w603, none, some w110, some w13, none, none,
  none, some w2, some w136, none, none, none, none, some w12, none, none, none, some w25,
  some w744, none, none, none, none, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, some w6990, some w416,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1716, some w799, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1844, some w2116, some w342, some w2535, none, some w902, some w526,
  some w80, some w1334, none, none, some w183, some w349, some w2592, none, some w917, none, some w85, some w1358,
  none, none, none, some w1431, some w9216, none, none, none, none, none, none, none,
  none, none, some w1968, some w168, some w8512, some w1520, none, none, none, none, none, none,
  none, some w2332, some w1480, some w10203, none, none, none, none, none, none, none, none,
  some w1847, some w174, none, none, none, none, none, none, none, none, none, some w1979,
  some w167, some w2548, none, none, none, none, none, none, none, none, some w1904, some w161,
  none, none, none, none, none, none, none, none, none, some w1998, none, none,
  none, none, none, none, none, none, none, none, none, some w6832, none, some w955,
  some w3509, none, none, none, none, none, none, none, none, some w2109, some w7772, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4965
]
private def group23_pathWords14 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 362514326305, 0, 517918177825, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517168304965, 581592814405, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982041735, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434087473, 14049384993, 18631729953, 22658261793, 0, 32369885985, 36344969761,
  40926266145, 45506446113, 0, 0, 14049315234, 18631729938, 22658261778, 0, 32369885970,
  0, 40926266130, 45506446098, 0, 0, 0, 18631729683, 22658261523, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23229767988,
  27793170740, 32323019060, 36349550900, 0, 0, 0, 0, 0, 0,
  0, 28078904133, 31837000517, 36131967813, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871430, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605735, 41373877607, 43506751111, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877608, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751113, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714495025, 0, 1164550945, 1416209185, 0, 0,
  0, 0, 0, 0, 0, 0, 1164550930, 1416209170, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452941620
]⟩

private def group23_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18047654978087, group23_pathWords14, 3, [0, 1, 3, 4]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group23_pathWords14.checked 18047654978087 = true from checked_of_cells (cells := group23_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w4188, none, some w8033, none, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w2771, none, some w215, none, none, none, none, none, none, some w66, some w6990, some w416,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1716, some w799, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1844, some w2116, some w14908, some w26385, some w1761, some w902, some w10200,
  some w80, some w1334, none, none, some w183, none, some w9215, none, some w917, none, some w85, some w1358,
  none, none, none, some w1431, some w111, none, none, none, none, none, none, none,
  none, none, some w1968, some w168, some w8512, some w1520, some w1587, some w1130, none, none, none, none,
  none, some w2332, some w1480, some w10203, some w1160, none, none, none, none, none, none, none,
  some w336, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, some w2548, none, none, none, none, none, none, none, none, some w1904, some w161,
  none, none, none, none, none, none, none, none, none, some w1998, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  some w17298, none, some w1499, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4965, none, some w3512, none, none, none,
  none, none, none, none, none, none, some w11105
]
private def group23_pathWords15 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 361724549665, 0, 516274166305, 0, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  516220950100, 0, 661982312020, 0, 0, 0, 0, 0, 0,
  444690731845, 517168304965, 581592814405, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982041735, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434087473, 14049384993, 18127165985, 22607731233, 27182799393, 32369885985, 35237829153,
  40926266145, 45506446113, 0, 0, 14049315234, 0, 22607784354, 0, 32369885970,
  0, 40926266130, 45506446098, 0, 0, 0, 18631729683, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23229767988,
  27793170740, 32323019060, 36349550900, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 28078904133, 31837000517, 36131967813, 41373894501, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43506751111, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877608, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751113, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 1412995617, 0, 2019902241,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452941620, 0, 1989812532, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1989813061
]⟩

private def group23_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17772785451559, group23_pathWords15, 3, [0, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group23_pathWords15.checked 17772785451559 = true from checked_of_cells (cells := group23_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w24, some w3698, some w469, none, none, some w603, none, some w110, some w13, none, none,
  none, some w468, none, none, none, none, none, some w12, none, none, none, some w1436,
  none, none, none, none, none, none, none, none, none, none, some w1630, none,
  some w1634, none, none, none, none, none, none, none, none, some w66, some w6990, some w416,
  none, none, none, none, none, none, none, none, some w74, none, some w812, none,
  none, none, none, none, none, none, none, some w81, some w7490, some w3092, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w2468, none, none, none, none, none, none,
  none, none, none, none, none, some w1844, some w25942, some w14922, some w2385, some w3830, some w902, some w526,
  some w80, some w1334, none, none, some w11250, some w14921, some w2384, none, some w917, none, some w85, some w1358,
  none, none, none, some w26193, some w7861, none, some w7888, none, none, none, none, none,
  none, none, some w26540, some w1571, some w8512, some w11400, none, none, none, none, none, none,
  none, some w2332, some w1480, some w10203, none, none, none, none, none, none, none, none,
  some w336, some w174, some w3287, some w1793, none, none, none, none, none, none, none, some w385,
  some w167, some w8591, none, none, none, none, none, none, none, none, some w1904, some w161,
  none, none, none, none, none, none, none, none, none, some w13163, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, some w1499, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3512
]
private def group23_pathWords16 : PathTable 10 := ⟨#[
  0, 182946518065, 224822467105, 298624590625, 0, 0, 517918177825, 0, 654820260385,
  728121033505, 0, 0, 0, 298624590610, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298624590355, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 379946934580, 0,
  516849017140, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517168304965, 581592814405, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982042215, 696108026215, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108025705,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434087473, 14051351073, 18663187233, 23746683681, 27788589601, 32369885985, 36344969761,
  40926266145, 45506446113, 0, 0, 14051404194, 18663187218, 23746683666, 0, 32369885970,
  0, 40926266130, 45506446098, 0, 0, 0, 18663186963, 23746683411, 0,
  32303063571, 0, 0, 0, 0, 0, 0, 0, 23733084468,
  27256299828, 32323019060, 35812679988, 0, 0, 0, 0, 0, 0,
  0, 28078904133, 31837000517, 36131967813, 0, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41376045174, 43506751606, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43506751591, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877608, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541432169, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 2019902241,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1989812532
]⟩

private def group23_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18047688524327, group23_pathWords16, 3, [0, 3, 6]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group23_pathWords16.checked 18047688524327 = true from checked_of_cells (cells := group23_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, none, some w1328, none, some w13, none, none,
  none, some w2, none, none, none, some w1559, none, some w12, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w461, none, none, none, none, none, some w4, none, some w68,
  none, some w3446, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w2591, some w1739, some w139, some w14, some w448, some w902, some w4355,
  some w80, some w41, none, none, some w1898, some w683, some w15, none, some w917, none, some w85, some w204,
  none, none, none, some w678, some w9219, none, some w297, none, some w16, some w92, none, none,
  none, none, some w1320, some w22, none, some w503, none, some w1746, none, none, none, none,
  none, some w1479, some w532, some w8539, none, some w1203, none, none, none, none, none, none,
  some w1502, some w23, none, some w9385, none, none, none, none, none, none, none, some w1467,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w1505, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w12504, none, none, some w250, none, some w1537, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, none, some w17776, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group23_pathWords17 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 0, 581519424145, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 581519517970,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 701188638565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9468016785, 13494548625, 18630613553, 23211909921, 27793175585, 32369885985, 36349555745,
  40926266145, 45507564577, 0, 0, 14049315090, 18630611250, 23211909906, 0, 32369885970,
  0, 40926266130, 45507564594, 0, 0, 0, 18630611235, 23211872835, 0,
  32369885715, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 0, 36349554980, 0, 43781748308, 0, 0, 0, 0,
  0, 27792585285, 31837065797, 36348965445, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 0, 43824289910, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1452946465, 0, 0,
  2271560481, 0, 2841985825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 0, 2736359269, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group23_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910417343031, group23_pathWords17, 3, [0, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group23_pathWords17.checked 17910417343031 = true from checked_of_cells (cells := group23_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, none, some w3191, some w1044, some w228, some w50, none, none, none, some w25,
  none, none, some w3190, some w1327, some w227, some w56, none, none, none, none, some w27, some w344,
  none, some w5898, none, some w461, none, none, none, none, none, some w31, none, some w846,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, none,
  none, none, none, none, some w436, some w683, some w15, none, some w1846, some w10213, some w124, some w88,
  none, none, none, some w678, some w111, none, some w1817, some w9289, some w123, some w93, none, none,
  none, none, some w563, some w82, some w12919, some w1272, none, some w1588, none, none, none, none,
  none, some w400, some w1402, some w5015, none, some w1203, none, none, none, none, none, none,
  some w479, some w90, none, none, none, none, none, none, none, none, none, some w662,
  some w113, some w7419, none, none, none, none, none, none, none, none, some w711, some w114,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3805, none, none, none,
  some w6055, some w2243, none, none, none, none, none, none, none, none, some w6056, some w6853,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17566
]
private def group23_pathWords18 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 517918167970, 581519383090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 0, 517918167715,
  581519383075, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 581592883540, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 15729124626, 18630611250, 23211909906, 0, 32369885490,
  36344797746, 40926265650, 45507564562, 0, 0, 0, 18630611235, 23211909651, 0,
  32369885475, 36344797731, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 31837069652, 36349555220, 0, 43513312852, 0, 0, 0, 0,
  0, 27793175061, 31837069637, 36349555221, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 43789937031, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 982930450, 0, 0, 0,
  2023117842, 2271847186, 0, 0, 0, 0, 0, 0, 0,
  0, 2023117843, 2271846931, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309100903
]⟩

private def group23_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18047856296527, group23_pathWords18, 3, [1, 2, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group23_pathWords18.checked 18047856296527 = true from checked_of_cells (cells := group23_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w4835, none, none, none, some w1733, none, some w13, none, none,
  none, none, none, none, none, some w3308, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w1495, none, none, none, none, some w77, some w490,
  none, some w3193, none, some w10459, none, none, none, none, none, some w66, none, some w416,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, some w1406, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w209, some w1282, none, some w902, some w11413,
  some w80, some w141, none, none, some w1898, some w10117, none, none, some w917, some w11412, some w85, some w142,
  none, none, none, some w678, some w111, none, none, none, none, some w11552, none, none,
  none, none, some w2593, some w168, some w7887, some w1520, none, some w1588, none, none, none, none,
  none, some w752, some w1480, some w4792, none, some w7966, none, none, none, none, none, none,
  some w862, some w174, none, none, none, none, none, none, none, none, none, some w1053,
  some w167, some w2349, none, none, none, none, none, none, none, none, some w1129, some w6180,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w23504,
  none, none, none, some w250, none, some w1537, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14638, none, some w3139,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6864
]
private def group23_pathWords19 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 289213553185, 0, 0, 0, 581519485585, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 581519481250,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 696213005635, 0, 0, 0, 0, 371390554420, 444690731860,
  0, 581592814420, 0, 696213005620, 0, 0, 0, 0, 0,
  444690731845, 0, 581592814405, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 726154892920, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630613537, 23211909681, 0, 32369885985, 36344900241,
  40926266145, 45507564321, 0, 0, 14049315090, 18075846930, 0, 0, 32369885970,
  36344895906, 40926266130, 45507564306, 0, 0, 0, 18630611235, 23211909651, 0,
  0, 0, 0, 43513312851, 0, 0, 0, 0, 23211872820,
  27793170740, 31837000532, 36349550900, 0, 43513312852, 0, 0, 0, 0,
  0, 27793170741, 31837000517, 36349550901, 0, 43538548581, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 45384680807, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 45384685176,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1129749025, 0, 0, 0,
  2271560481, 0, 2841985825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271810100, 0, 2844222772, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2719176312
]⟩

private def group23_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17772978389799, group23_pathWords19, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group23_pathWords19.checked 17772978389799 = true from checked_of_cells (cells := group23_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w994, some w603, some w6558, some w110, some w13, none, none,
  none, some w2, none, none, none, some w1559, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w1495, none, none, none, none, some w77, none,
  none, some w426, none, some w461, none, none, none, none, none, some w66, none, some w416,
  none, none, none, none, none, none, none, none, some w74, none, none, some w7498,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, some w32387, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2591, none, some w2208, none, none, none, some w526,
  none, some w449, none, none, none, some w2246, none, none, none, some w27668, none, some w204,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1520, none, some w9390, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w161,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6832, none, some w955,
  none, none, none, some w250, none, some w1537, none, none, none, some w2109, none, none,
  none, some w1021, none, some w4322, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14638, none, some w24968,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w10089
]
private def group23_pathWords20 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434923674145, 517918177825, 580698675745, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 581519517970,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 696213005635, 0, 0, 0, 0, 371390554420, 0,
  0, 591129704020, 0, 700643309140, 0, 0, 0, 0, 0,
  444690731845, 0, 581592814405, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 696212993110, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696210768760, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9468016785, 0, 18632700705, 0, 0, 0, 36344969761,
  0, 45507564593, 0, 0, 0, 18632700690, 0, 0, 0,
  36293667090, 0, 45507564594, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 36349550900, 0, 45384693332, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714495025, 0, 1164550945, 0, 0, 0,
  2271560481, 0, 2841985825, 0, 0, 0, 1164550930, 0, 0,
  0, 2271560466, 0, 2841985810, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271810100, 0, 2719573812, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2841985912
]⟩

private def group23_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18047856427559, group23_pathWords20, 2, [0, 1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group23_pathWords20.checked 18047856427559 = true from checked_of_cells (cells := group23_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, some w11638, none, some w11690, some w1044, some w228, some w50, none, none, none, some w25,
  some w13284, none, some w13344, some w1327, some w227, some w56, none, none, none, none, some w27, none,
  some w15594, none, some w598, some w461, none, none, none, none, none, some w31, none, some w846,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, none,
  none, none, none, none, none, some w683, some w15, some w1618, some w1846, some w11396, some w124, some w88,
  none, none, none, some w678, some w111, some w2287, some w1817, some w12964, some w123, some w93, none, none,
  none, none, some w563, some w82, some w18461, some w1272, some w2449, some w1009, none, none, none, none,
  none, some w675, some w1402, some w5555, some w1057, some w1203, none, none, none, none, none, none,
  some w725, some w90, none, none, none, none, none, none, none, none, none, some w781,
  some w113, some w6164, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4534, none, none, some w6056, none,
  none, none, none, none, none, none, none, none, some w5488
]
private def group23_pathWords21 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361187678770, 0, 515737295410, 581519383090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361187678755, 0, 515737295395,
  581519383075, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  515717633620, 0, 662265427540, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 0, 18630611250, 23211909906, 27180702258, 32369885490,
  34700958258, 40926265650, 45507564562, 0, 0, 0, 18630611235, 23211909651, 27180702243,
  32369885475, 34700958243, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32231822932, 36349555220, 41374217812, 43790136916, 0, 0, 0, 0,
  0, 27793170757, 31837069637, 36349550917, 41391589221, 43790206821, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43507870087, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164550675, 0,
  0, 2023117843, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1989816852
]⟩

private def group23_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18047858393615, group23_pathWords21, 3, [2, 3, 6]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group23_pathWords21.checked 18047858393615 = true from checked_of_cells (cells := group23_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w4188, none, some w8033, some w1733, none, some w13, none, none,
  none, some w9413, none, none, none, some w3308, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w1495, none, none, none, none, some w77, none,
  some w2771, none, some w215, some w3203, none, none, none, none, none, some w66, none, some w416,
  none, some w32388, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w6579, none, none,
  none, none, none, none, none, none, some w94, some w1406, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2591, none, some w14908, some w1282, some w1761, some w902, some w10200,
  some w80, some w449, none, none, some w1898, some w683, some w26386, none, some w917, none, some w85, some w204,
  none, none, none, some w678, some w111, none, none, none, none, none, none, none,
  none, none, some w2593, some w168, some w18466, some w1520, some w5277, some w29040, none, none, none, none,
  none, some w3393, some w1480, some w15185, some w1160, some w6525, none, none, none, none, none, none,
  some w3400, some w174, none, some w8594, none, none, none, none, none, none, none, some w2811,
  some w167, some w2349, none, none, none, none, none, none, none, none, some w2761, some w29039,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w14603, some w250, none, some w1537, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w11126, none, some w2588, none, none, none, none, none, none,
  none, none, none, some w1595
]
private def group23_pathWords22 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 361724549665, 0, 516274166305, 581519485585, 0,
  728121033505, 0, 0, 0, 298089388450, 0, 0, 0, 581519481250,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 696213005635, 0, 0, 0, 0, 371390554420, 0,
  516220950100, 0, 661982312020, 726155163220, 0, 0, 0, 0, 0,
  444690731845, 0, 581592814405, 0, 696210916165, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696212735335, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 726154892920, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9468016785, 0, 18127165985, 23211909681, 27182799393, 32369885985, 35237829153,
  40926266145, 45507564593, 0, 0, 14049315090, 18630611250, 22607784210, 0, 32369885970,
  0, 40926266130, 45507564594, 0, 0, 0, 18630611235, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211872820,
  27793170740, 32264787540, 36349550900, 38960395860, 43513182260, 0, 0, 0, 0,
  0, 27792581445, 31837000517, 36348961605, 41373894501, 45384697701, 0, 0, 0,
  0, 0, 0, 32364442710, 36945605718, 0, 43513295958, 0, 0,
  0, 0, 0, 0, 0, 36794746215, 41373877607, 45384680807, 0,
  0, 0, 0, 0, 0, 0, 0, 38960125560, 43513173048,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2023117873,
  2271560481, 0, 2841985825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2299741543, 0, 2719171943,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2721339000
]⟩

private def group23_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17772986778151, group23_pathWords22, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group23_pathWords22.checked 17772986778151 = true from checked_of_cells (cells := group23_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w469, none, none, none, none, none, none, none, none,
  some w26, some w468, none, some w11675, some w3191, some w1044, some w228, some w50, none, none, none, some w1436,
  none, some w11674, some w3190, some w1327, some w227, some w56, none, none, none, none, some w5604, none,
  some w5614, none, none, some w461, none, none, none, none, none, some w31, none, some w846,
  none, none, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, none, some w6584, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w5913, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w11279, some w2385, none, some w2974, none,
  none, none, none, none, none, some w26195, some w2384, some w8494, some w2973, some w913, some w124, some w88,
  none, none, none, some w26194, some w7861, some w7871, some w7888, some w881, some w123, some w93, none, none,
  none, none, some w12839, some w986, some w12929, some w6474, none, some w1588, none, none, none, none,
  none, some w675, some w1402, some w5555, none, some w1203, none, none, none, none, none, none,
  some w725, some w90, some w4811, some w2081, none, none, none, none, none, none, none, some w781,
  some w113, some w10325, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w13162, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4534, none, none, some w6056, none,
  none, none, none, none, none, none, none, none, some w5488
]
private def group23_pathWords23 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298624590625, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298624590610, 0, 444617300530, 517918167970, 581519383090,
  654820250530, 728121033010, 0, 0, 0, 298624590355, 0, 444617300515, 517918167715,
  581519383075, 654820250275, 728121032995, 0, 0, 0, 0, 379946938900, 0,
  516849021460, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637874535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637874025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18664036897, 23746683681, 0, 32303063841, 0,
  0, 0, 0, 0, 0, 18664034610, 23746683666, 27788579746, 32303063826,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 18664034595, 23746683411, 27788579491,
  32303063571, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23746683412,
  27256304148, 32303063572, 35812684308, 0, 43513312852, 0, 0, 0, 0,
  0, 27793170757, 31837069637, 36349550917, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 41373948022, 43789867126, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43790206311, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507877737, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164550675, 0,
  0, 2023117843, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1989816852
]⟩

private def group23_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18047889850895, group23_pathWords23, 3, [2, 3, 6]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group23_pathWords23.checked 18047889850895 = true from checked_of_cells (cells := group23_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w9420, none, none, some w807, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w77, none,
  none, none, none, some w419, none, none, none, none, none, some w66, none, some w416,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, some w89, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w12824, some w15044, some w902, some w27797,
  some w80, some w41, none, none, some w183, some w121, none, none, some w917, some w1573, some w85, some w204,
  none, none, none, some w158, some w111, none, some w297, some w2170, some w16, some w92, none, none,
  none, none, some w156, some w168, none, some w1520, none, some w1036, none, none, none, none,
  none, some w191, some w1480, some w2337, none, some w1110, none, none, none, none, none, none,
  some w222, some w174, none, none, none, none, none, none, none, none, none, some w272,
  some w167, some w187, none, none, none, none, none, none, none, none, some w347, some w8620,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, some w11041, some w9969,
  none, none, none, none, none, some w1537, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4534, none, none, none, none,
  none, some w4321, none, none, none, none, none, none, none, none, none, some w17739
]
private def group23_pathWords24 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 371390555185, 0, 0, 581519514145, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 581592814405, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211881505, 27793171505, 32369885985, 36349551665,
  40926266145, 45507564577, 0, 0, 14049315234, 18630611730, 0, 0, 32369885970,
  36344969634, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  32369885715, 36344965779, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793170740, 0, 36349550900, 0, 43546867284, 0, 0, 0, 0,
  0, 27792708165, 31837000517, 36349088325, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32366470230, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41373877607, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 45418305144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 878090785, 1164550705, 0, 0, 0,
  0, 0, 2841985825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164550675, 0,
  0, 0, 0, 0, 2841985555, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2719192660
]⟩

private def group23_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17773783695927, group23_pathWords24, 3, [0, 2, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group23_pathWords24.checked 17773783695927 = true from checked_of_cells (cells := group23_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w8035, some w1592, some w614, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w1039, none, some w419, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, some w1297, some w11411,
  some w79, some w41, none, none, some w17, some w121, some w15, none, none, none, none, some w456,
  none, none, none, some w158, some w111, none, some w297, some w2170, some w16, some w176, none, none,
  none, none, some w156, some w22, some w5543, some w503, none, some w2218, none, none, none, none,
  none, some w146, some w532, some w1819, none, some w1110, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, some w187, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, none, some w1296, none, some w5788, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w8414, none, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1581
]
private def group23_pathWords25 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517918173745, 581519452465, 654820256305,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 581592879700, 0, 696113460820, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 32369885745, 36344867121,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  0, 0, 43914847554, 0, 0, 0, 18630613539, 23211909651, 0,
  32369885715, 36344965779, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 31837065812, 36349554980, 0, 43914847524, 0, 0, 0, 0,
  0, 27793174821, 31837065797, 36349554981, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 0,
  2271847201, 0, 2744538145, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271818020, 0, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735887992
]⟩

private def group23_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18048661602967, group23_pathWords25, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group23_pathWords25.checked 18048661602967 = true from checked_of_cells (cells := group23_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w137, none, some w603, some w807, some w110, some w13, none, none,
  none, some w2, some w136, none, none, none, none, some w12, none, none, none, some w25,
  some w744, none, none, none, none, none, none, none, none, none, some w77, none,
  none, none, none, some w419, none, none, none, none, none, some w66, some w1405, some w416,
  none, some w5089, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2071, none, some w116, some w1319, none, none, none,
  none, some w1275, none, none, none, some w121, some w1412, none, none, none, none, some w1349,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w264, none, none, none, none, some w1036, none, none, none, none,
  none, none, none, none, none, some w5856, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6832, none, some w3508,
  some w1106, none, none, none, none, some w1537, none, none, none, some w7770, some w1840, none,
  none, none, none, some w4322, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4965, none, none, none, none, some w1943,
  none, none, none, none, none, none, none, none, none, some w3264
]
private def group23_pathWords26 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 362514326305, 0, 517918177825, 581519514145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 581592814405, 0, 696113460805, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157105, 0, 18630611745, 22657143585, 0, 0, 0,
  0, 45507560225, 0, 0, 0, 18630611730, 22657143570, 0, 0,
  0, 0, 45507560210, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  0, 0, 0, 0, 43546867284, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 43546867269, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714495025, 0, 1182307105, 1450742561, 0, 0,
  0, 0, 2841985825, 0, 0, 0, 1182307090, 1450742546, 0,
  0, 0, 0, 2841985810, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452941620, 0, 0, 0, 0, 2744677972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2744677957
]⟩

private def group23_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18048661611047, group23_pathWords26, 2, [0, 1, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group23_pathWords26.checked 18048661611047 = true from checked_of_cells (cells := group23_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w2768, some w84, some w603, some w666, some w110, some w13, none, none,
  none, some w2, none, some w83, none, some w665, none, some w12, none, none, none, some w25,
  none, some w322, none, some w1732, none, none, none, none, none, none, some w77, none,
  none, none, none, some w419, none, none, none, none, none, some w66, none, some w416,
  none, some w5911, none, none, none, none, none, none, some w74, none, none, some w4039,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, some w32365, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w8481, some w1216, some w902, some w10206,
  some w80, some w449, none, none, some w183, some w121, some w8480, some w1232, some w917, some w10205, some w85, some w204,
  none, none, none, some w158, some w9217, some w1789, some w9248, some w11403, none, none, none, none,
  none, none, some w264, some w168, none, some w1520, none, some w1036, none, none, none, none,
  none, some w308, some w1480, some w2755, some w2299, some w29013, none, none, none, none, none, none,
  some w336, some w174, none, some w6165, none, none, none, none, none, none, none, some w385,
  some w167, some w29012, none, none, none, none, none, none, none, none, some w455, some w29083,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, some w11145, some w1537, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4318, some w25229, none, none, none, none, none, none, none, none,
  none, some w10055
]
private def group23_pathWords27 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371924941345, 434991899425, 517918177825, 580985135905, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 580985135890,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  580985135635, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 581592814405, 0, 696108157285, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 696113460310, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696113321080, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 23245308705, 27186991905, 32369885985, 36311569185,
  40926266145, 45507564593, 0, 0, 14049315234, 18630611730, 23245308690, 27186991890, 32369885970,
  36311569170, 40926266130, 45507564594, 0, 0, 0, 18630613539, 22672941587, 27186993699,
  31229321747, 36311570979, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36349550900, 0, 43546867284, 0, 0, 0, 0,
  0, 27793171269, 31837000517, 36349551429, 41373878117, 43507083077, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 43546866774, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43507082567, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43546727544,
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
  0, 0, 0, 0, 0, 0, 0, 0, 2585867384,
  2744538232, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719171945
]⟩

private def group23_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18048661864999, group23_pathWords27, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group23_pathWords27.checked 18048661864999 = true from checked_of_cells (cells := group23_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w4395, none, some w627, some w807, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w1607, none, some w62, some w659, none, none, none, none, none, some w66, none, some w416,
  none, some w1190, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w325, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w14, some w2668, some w902, some w526,
  some w80, some w2764, none, none, some w183, some w121, some w15, none, some w917, some w1573, some w85, some w204,
  none, none, none, some w158, some w111, none, some w18464, none, some w3068, none, none, none,
  none, none, some w264, some w168, some w15092, some w1520, some w1345, some w19271, none, none, none, none,
  none, some w308, some w18456, some w2755, some w15276, some w29879, none, none, none, none, none, none,
  some w336, some w174, none, some w1356, none, none, none, none, none, none, none, some w385,
  some w2213, some w2028, none, none, none, none, none, none, none, none, some w455, some w15467,
  none, none, none, none, none, none, none, none, none, some w5576, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, none, none, some w11145, some w1537, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17629, some w17916,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w10055
]
private def group23_pathWords28 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361760192545, 0, 508219267105, 581519514145, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  515953563220, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690731845, 0, 581592814405, 0, 727586050885, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 23211909921, 27182929953, 32369885985, 36344969761,
  40926266145, 43827755041, 0, 0, 14049315234, 18630611730, 23211909906, 0, 32369885970,
  36344969634, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  32256910659, 0, 41381487939, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32247092820, 36349550900, 39479440980, 45474128180, 0, 0, 0, 0,
  0, 27793171269, 31834903365, 36349551429, 40391283525, 45474128709, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 40837006695, 45502121319, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 45471772968,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43628516409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 0,
  0, 2522102305, 2841985825, 0, 0, 0, 0, 0, 0,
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

private def group23_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18048665797159, group23_pathWords28, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group23_pathWords28.checked 18048665797159 = true from checked_of_cells (cells := group23_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w4629, none, some w646, some w1592, some w38, some w847, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w2771, none, some w215, some w419, none, none, none, none, none, some w4, none, some w68,
  none, some w194, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w2747, some w12926, some w2809,
  some w1298, some w283, none, none, some w17, some w121, some w15, none, some w4152, none, some w267, some w1852,
  none, none, none, some w158, some w111, none, some w297, some w2170, some w16, some w92, none, none,
  none, none, some w156, some w22, some w15096, some w503, some w1587, some w2902, none, none, none, none,
  none, some w191, some w2497, some w2337, some w2503, some w3860, none, none, none, none, none, none,
  some w222, some w23, none, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w347, some w2257,
  none, none, none, none, none, none, none, none, none, some w9373, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, none, some w3518, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9180
]
private def group23_pathWords29 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361491757105, 0, 516379005985, 581519452465, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  516220950100, 0, 661982312020, 696113460820, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 727586116165, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181881393, 32272438305, 35342668833,
  39601984545, 43896951841, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32273687874,
  0, 41398265154, 45424796994, 0, 0, 0, 18630613539, 23211909651, 0,
  32369885715, 36344965779, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32265377364, 36349554980, 41376314964, 45474132260, 0, 0, 0, 0,
  0, 27792708165, 31834968645, 36349088325, 40391348805, 45474132549, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 45471768888,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43559319609, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 0, 2842133281, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2842133284
]⟩

private def group23_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18048669991447, group23_pathWords29, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group23_pathWords29.checked 18048669991447 = true from checked_of_cells (cells := group23_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w4188, none, some w603, some w807, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w2771, none, some w215, some w419, none, none, none, none, none, some w66, none, some w416,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w14, some w1761, some w902, some w526,
  some w80, some w449, none, none, some w183, some w121, some w15, none, some w917, some w1573, some w85, some w204,
  none, none, none, some w158, some w111, none, none, none, none, none, none, none,
  none, none, some w264, some w168, some w15096, some w1520, some w1587, some w1130, none, none, none, none,
  none, some w308, some w1480, some w2755, some w1160, some w1110, none, none, none, none, none, none,
  some w336, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, some w2763, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, some w3130, none, none, some w1537, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3512, none, none, some w6865,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2588
]
private def group23_pathWords30 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361724549665, 0, 517918177825, 581519514145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  516220950100, 0, 661982312020, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 581592814405, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 23211909921, 27182799393, 32369885985, 36344969761,
  40926266145, 45507564593, 0, 0, 14049315234, 18630611730, 23211909906, 0, 32369885970,
  36344969634, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32265377364, 36349550900, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 27793171269, 31837000517, 36349551429, 41373894501, 43507091301, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43541424519, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 1985231393,
  0, 0, 2841985825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1989812532, 0, 0, 2721609300, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2719171943
]⟩

private def group23_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18048669991463, group23_pathWords30, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group23_pathWords30.checked 18048669991463 = true from checked_of_cells (cells := group23_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells31 : List (Option (WordWitness 10)) := [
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
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, some w17695, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6413
]
private def group23_pathWords31 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 2586085221, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586072696
]⟩

private def group23_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18047604638231, group23_pathWords31, 3, [4, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group23_pathWords31.checked 18047604638231 = true from checked_of_cells (cells := group23_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w24, some w3698, some w469, none, some w5609, some w603, some w807, some w110, some w13, none, none,
  none, some w468, none, none, none, none, none, some w12, none, none, none, some w1436,
  none, none, none, none, none, none, none, none, none, none, some w1630, none,
  some w1634, none, none, some w419, none, none, none, none, none, some w66, none, some w416,
  none, none, none, none, none, none, none, none, some w74, none, some w812, none,
  none, none, none, none, none, none, none, some w81, none, some w3092, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w2468, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w11278, some w2385, some w3830, some w902, some w526,
  some w80, some w449, none, none, some w11250, some w11277, some w2384, some w6458, some w917, some w1573, some w85, some w204,
  none, none, none, some w10120, some w7861, none, some w7888, none, none, none, none, none,
  none, none, some w12840, some w1571, some w12930, some w11400, none, some w1036, none, none, none, none,
  none, some w308, some w1480, some w2755, none, some w1110, none, none, none, none, none, none,
  some w336, some w174, some w3287, some w1793, none, none, none, none, none, none, none, some w385,
  some w167, some w6162, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w13163, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, some w14592, none, none, some w1537, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3512, none, none, some w1943,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2588
]
private def group23_pathWords32 : PathTable 10 := ⟨#[
  0, 182946518065, 224822467105, 298624590625, 0, 444617431585, 517918177825, 581519514145, 654820260385,
  728121033505, 0, 0, 0, 298624590610, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298624590355, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 379946934580, 0,
  516849017140, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 581592814405, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108026215, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108025705,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18664035105, 23746683681, 27788589601, 32369885985, 36344969761,
  40926266145, 45507564593, 0, 0, 14051404194, 18664035090, 23746683666, 27788589474, 32369885970,
  36344969634, 40926266130, 45507564594, 0, 0, 0, 18664036899, 23746683411, 0,
  32303063571, 0, 0, 0, 0, 0, 0, 0, 23746683444,
  27256299828, 32303063604, 35812679988, 0, 43546867284, 0, 0, 0, 0,
  0, 27793171269, 31837000517, 36349551429, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41376045174, 43506751606, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43507090791, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541432169, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 2018939681,
  0, 0, 2841985825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1989812532, 0, 0, 2744677972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2719171943
]⟩

private def group23_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18048695157287, group23_pathWords32, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group23_pathWords32.checked 18048695157287 = true from checked_of_cells (cells := group23_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w137, none, some w603, some w70, some w110, some w13, none, none,
  none, some w2, some w136, none, none, some w69, none, some w12, none, none, none, some w25,
  some w744, none, none, some w255, none, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, some w1405, some w416,
  none, some w1151, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2071, some w2439, some w340, some w1156, some w5812, some w902, some w3536,
  some w80, some w1275, none, none, some w183, some w359, some w1174, none, some w917, some w3535, some w85, some w1349,
  none, none, none, some w1463, some w111, none, some w1432, some w10212, none, none, none, none,
  none, none, some w264, some w168, none, some w1520, none, none, none, none, none, none,
  none, some w308, some w1480, some w2755, none, some w3683, none, none, none, none, none, none,
  some w1847, some w174, none, some w2818, none, none, none, none, none, none, none, some w1979,
  some w167, some w8592, none, none, none, none, none, none, none, none, some w2171, some w161,
  none, none, none, none, none, none, none, none, none, some w2396, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w9126, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w12586
]
private def group23_pathWords33 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 362514326305, 0, 517918177825, 581519909665, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 581519909650,
  0, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  581519909395, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 581592814405, 0, 696108287845, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157105, 14067210785, 18916942625, 23211885345, 27792783905, 32369885985, 36344275745,
  40926266145, 45507560225, 0, 0, 14049315234, 18916942610, 23211885330, 0, 32369885970,
  36344275730, 40926266130, 45507560210, 0, 0, 0, 18916942355, 23211909651, 0,
  31764095507, 36344275475, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36349550900, 0, 0, 0, 0, 0, 0,
  0, 27793171269, 31837000517, 36349551429, 0, 43541694309, 0, 0, 0,
  0, 0, 0, 32373871430, 36945605718, 0, 43506767990, 0, 0,
  0, 0, 0, 0, 0, 36945605735, 41373877607, 43506755975, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877880, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506755465, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2023113505,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309108839
]⟩

private def group23_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18049735352871, group23_pathWords33, 3, [0, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group23_pathWords33.checked 18049735352871 = true from checked_of_cells (cells := group23_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, none, none, none, some w8048, none, some w13, none, none,
  none, none, none, none, none, some w3308, none, some w12, none, none, none, some w25,
  none, none, none, some w255, none, some w1495, none, none, none, none, some w77, none,
  none, none, none, some w5367, none, none, none, none, none, some w66, none, some w416,
  none, some w1151, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, some w1406, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2591, none, some w209, some w1156, none, some w902, some w4592,
  some w80, some w449, none, none, some w1898, some w683, some w1174, none, some w917, some w5826, some w85, some w204,
  none, none, none, some w678, some w111, none, some w1432, some w5553, none, none, none, none,
  none, none, some w2593, some w168, none, some w1520, none, some w1588, none, none, none, none,
  none, some w3393, some w1480, some w15185, none, some w7966, none, none, none, none, none, none,
  some w3400, some w174, none, some w2818, none, none, none, none, none, none, none, some w2811,
  some w167, some w2349, none, none, none, none, none, none, none, none, some w2761, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, some w6832, none, none,
  none, none, none, some w250, none, some w1537, none, none, none, none, none, none,
  none, some w1021, none, some w4322, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1595
]
private def group23_pathWords34 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 0, 0, 581519909425, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 581519481250,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  581519909395, 0, 696213005635, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 696616777300, 0, 0, 0, 0, 0,
  444690731845, 0, 581592814405, 0, 696108287845, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 726154892920, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9468016785, 0, 18630613537, 23211885345, 0, 32369885985, 36344994337,
  40926266145, 45507564593, 0, 0, 14049315090, 18630611250, 23211885330, 0, 32369885970,
  36344992050, 40926266130, 45507564594, 0, 0, 0, 18630611235, 23211909651, 0,
  31764095507, 36344992035, 0, 0, 0, 0, 0, 0, 23211872820,
  27793170740, 0, 36349550900, 0, 43513312852, 0, 0, 0, 0,
  0, 27792581445, 31837000517, 36348961605, 0, 43538548581, 0, 0, 0,
  0, 0, 0, 32364442710, 36945605718, 0, 43506767990, 0, 0,
  0, 0, 0, 0, 0, 36794746215, 41373877607, 45384680807, 0,
  0, 0, 0, 0, 0, 0, 0, 38960125560, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714495025, 0, 0, 0, 0, 0,
  2271560481, 0, 2841985825, 0, 0, 0, 0, 0, 0,
  0, 2271560466, 0, 2841985810, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2721339000
]⟩

private def group23_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17775125873191, group23_pathWords34, 3, [0, 1, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group23_pathWords34.checked 17775125873191 = true from checked_of_cells (cells := group23_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w7443, none, some w8035, some w70, some w614, some w117, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, some w25,
  none, none, none, some w255, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w419, none, none, none, none, none, some w4, none, some w68,
  none, some w178, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w12876, some w320, some w1323,
  some w79, some w41, none, none, some w17, some w121, some w15, none, some w328, some w1333, none, some w456,
  none, none, none, some w158, some w280, none, some w297, some w2542, some w16, some w92, none, none,
  none, none, some w156, some w22, none, some w503, none, some w1036, none, none, none, none,
  none, some w191, some w532, some w2337, none, some w1110, none, none, none, none, none, none,
  some w222, some w23, none, some w918, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1296, none, some w5788, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group23_pathWords35 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390163505, 0, 517918173745, 581519909665, 654820256305,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  581519909395, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792779825, 31764095777, 36344992545,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 31764095762,
  36344992530, 0, 43914847554, 0, 0, 0, 18630613539, 23211885075, 0,
  32369885715, 36344994339, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36349554980, 0, 43546867284, 0, 0, 0, 0,
  0, 27792708165, 31837065797, 36349088325, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271847201, 0, 2744538145, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group23_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18050809086487, group23_pathWords35, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group23_pathWords35.checked 18050809086487 = true from checked_of_cells (cells := group23_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w937, none, some w603, some w70, some w110, some w13, none, none,
  none, some w2, none, none, none, some w69, none, some w12, none, none, none, some w25,
  none, none, none, some w255, none, none, none, none, none, none, some w77, none,
  none, none, none, some w419, none, none, none, none, none, some w66, none, some w416,
  none, some w1151, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, some w4654, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w1156, some w5812, some w902, some w1323,
  some w80, some w449, none, none, some w183, some w121, some w1174, none, some w917, some w1333, some w85, some w204,
  none, none, none, some w158, some w111, none, some w1432, some w2542, none, none, none, none,
  none, none, some w264, some w168, none, some w1520, none, some w1036, none, none, none, none,
  none, some w308, some w1480, some w2755, none, some w1110, none, none, none, none, none, none,
  some w336, some w174, none, some w2818, none, none, none, none, none, none, none, some w385,
  some w167, some w6507, none, none, none, none, none, none, none, none, some w455, some w161,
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
private def group23_pathWords36 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390167585, 0, 517918177825, 581519909665, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  581519909395, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 581592814405, 0, 696108287845, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696113190520, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 23211885345, 27792783905, 32369885985, 36344992545,
  40926266145, 45507564593, 0, 0, 14049315234, 18630611730, 23211885330, 0, 32369885970,
  36344992530, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  31764095507, 36344994339, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36349550900, 0, 43546867284, 0, 0, 0, 0,
  0, 27793171269, 31837000517, 36349551429, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 43506767990, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43507074407, 0,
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

private def group23_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18050809086503, group23_pathWords36, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group23_pathWords36.checked 18050809086503 = true from checked_of_cells (cells := group23_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w6547, some w8035, some w31430, some w614, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, none, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w3571, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w14, some w1233, some w1297, some w350,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, some w360, none, none,
  none, none, none, some w158, some w111, some w368, some w297, some w4159, some w16, some w92, none, none,
  none, none, some w73, some w22, some w622, some w503, none, none, none, none, none, none,
  none, some w87, some w532, some w1188, none, none, none, none, none, none, none, none,
  some w96, some w23, none, some w1377, none, none, none, none, none, none, none, some w115,
  some w35, some w6168, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3954, some w1296, none, some w4129, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24436, none, some w351, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group23_pathWords37 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444685625905, 517918173745, 581587708465, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386219640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211909921, 27792851505, 32369885745, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36345324306, 0, 0, 0, 0, 0, 18630613539, 23211909651, 27792851475,
  32369885715, 36349231635, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 31769375012, 36349554980, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138727, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985585953,
  2271847201, 0, 2841985585, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309113191, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group23_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18051882828311, group23_pathWords37, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group23_pathWords37.checked 18051882828311 = true from checked_of_cells (cells := group23_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w989, none, some w1859, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w109,
  none, none, none, some w1113, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1093, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w213, some w369, some w14, some w26928, some w1644, some w914,
  some w80, some w982, none, none, some w183, some w377, some w15, some w1763, none, some w988, some w85, some w1015,
  none, none, none, some w1269, some w111, some w3273, none, none, none, some w176, none, none,
  none, none, some w1617, some w168, some w352, some w18704, some w1554, some w19272, none, none, none, none,
  none, some w146, some w169, some w1848, none, none, none, none, none, none, none, none,
  some w159, some w3666, none, none, none, none, none, none, none, none, none, some w200,
  some w167, none, none, none, none, none, none, none, none, none, some w234, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, some w2327, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w5500, some w1581, none, none, none, none, none, none, none, none,
  none, some w10059
]
private def group23_pathWords38 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690810145, 0, 590395750945, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690797140,
  0, 0, 0, 728121024820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 15729124641, 18630681377, 23211909921, 27810546977, 32373949729, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315234, 18630681362, 23211909906, 27793175634, 0,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 23211909651, 27793171779,
  0, 0, 0, 45507564051, 0, 0, 0, 0, 23212990772,
  27793170740, 32373936724, 36899725620, 40926257460, 45489660212, 0, 0, 0, 0,
  0, 27793174821, 32373871429, 36400403269, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36400468566, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 2539995937, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586990200,
  2735887992, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735887993
]⟩

private def group23_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18056177795751, group23_pathWords38, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group23_pathWords38.checked 18056177795751 = true from checked_of_cells (cells := group23_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w823, none, some w431, some w13376, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w72, some w1510, none, none, none, none, none, none, none, some w66, none, none,
  none, some w154, none, none, none, none, none, none, some w74, some w1093, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w369, some w14, none, some w18530, some w914,
  some w80, some w982, none, none, some w183, some w377, some w15, none, some w1387, some w988, some w85, some w1015,
  none, none, none, some w1269, some w111, none, some w2290, some w15194, none, none, none, none,
  none, none, some w1617, some w168, some w2675, some w266, none, some w1196, none, none, none, none,
  none, some w1870, some w169, some w15217, some w1182, some w15473, none, none, none, none, none, none,
  some w1977, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w14482,
  none, none, some w3130, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w1788, some w14656, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230
]
private def group23_pathWords39 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361760323105, 0, 517983196705, 582407706145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517982987860, 582407497300, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 18630681377, 23211909921, 0, 32651892257, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315234, 18630681362, 23211909906, 0, 32373949794,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 23211909651, 0,
  32373892419, 36400424259, 0, 0, 0, 0, 0, 0, 23212990772,
  27793170740, 32651683412, 36946650708, 0, 45507551540, 0, 0, 0, 0,
  0, 27810468677, 32373871429, 36899525445, 40926057285, 45489460037, 0, 0, 0,
  0, 0, 0, 32650638422, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1135179297, 0, 0, 1985231393,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023366964, 2306220340, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671
]⟩

private def group23_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18056177797671, group23_pathWords39, 3, [0, 3, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group23_pathWords39.checked 18056177797671 = true from checked_of_cells (cells := group23_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w24, some w5879, some w4835, some w15521, none, none, none, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  some w744, none, none, none, none, none, none, none, none, none, some w77, some w490,
  some w5071, some w31469, none, none, none, none, none, none, none, some w66, some w1405, some w9453,
  none, none, none, none, none, none, none, none, some w4852, some w31468, none, none,
  none, none, none, none, none, none, none, some w5342, none, none, none, none,
  none, none, none, none, none, none, some w5351, some w32343, none, none, none, none,
  none, none, none, none, none, some w5364, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1617, some w168, some w1322, some w12997, none, none, none, none, none, none,
  none, some w752, some w169, some w1848, none, none, none, none, none, none, none, none,
  some w1847, some w15193, none, none, none, none, none, none, none, none, none, some w1979,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w12499, some w9991, some w1788, some w3956, none, none,
  none, none, none, none, none, some w23909, some w9128, some w24326, none, none, none, none,
  none, none, none, none, some w24188, some w12584, none, none, none, none, none, none,
  none, none, none, some w12586
]
private def group23_pathWords40 : PathTable 10 := ⟨#[
  0, 182946518065, 228815575585, 289213553185, 357664594465, 0, 0, 0, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  517981943140, 582406452580, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 582406452325, 0, 0, 0, 0, 0, 0,
  0, 0, 517981943110, 582406452550, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129695335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982103160, 696109000600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696109000585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23212990772,
  27793170740, 32373871444, 36400403284, 0, 0, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 36400403269, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871430, 36400403270, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605735, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450811956, 1738154292, 2023366964, 2275025204, 0, 0, 0, 0, 0,
  0, 0, 1738154293, 2023366965, 2275025205, 0, 0, 0, 0,
  0, 0, 0, 0, 2040664902, 2309100358, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309108839
]⟩

private def group23_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17781299897127, group23_pathWords40, 2, [3, 4, 5, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group23_pathWords40.checked 17781299897127 = true from checked_of_cells (cells := group23_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w137, none, none, some w1859, some w110, some w13, none, none,
  none, some w2, some w136, none, none, none, none, some w12, none, none, none, some w25,
  some w744, none, none, none, none, none, none, none, none, none, some w77, none,
  some w265, some w4412, none, none, none, none, none, none, none, some w66, some w6555, some w31470,
  none, none, none, none, none, none, none, none, some w74, some w1093, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w369, some w2883, none, none, some w914,
  some w80, some w982, none, none, some w183, some w377, some w3825, none, none, some w988, some w85, some w1015,
  none, none, none, some w1269, some w11294, none, none, none, none, none, none, none,
  none, none, some w1617, some w168, some w6128, some w1143, none, none, none, none, none, none,
  none, some w1870, some w169, some w1848, none, none, none, none, none, none, none, none,
  some w1847, some w15193, none, none, none, none, none, none, none, none, none, some w1979,
  some w167, none, none, none, none, none, none, none, none, none, some w2171, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9972,
  some w2280, none, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w12499, none, none, some w3956, none, none,
  none, none, none, none, none, none, none, some w2111
]
private def group23_pathWords41 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 362514326305, 0, 0, 590395750945, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 582406452820, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517981943365, 582406452805, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 18630681377, 22657213217, 0, 0, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315234, 18630681362, 22657213202, 0, 0,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 22657212947, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23212990772,
  27793170740, 32650638932, 36945606228, 0, 0, 0, 0, 0, 0,
  0, 27810468677, 32373871429, 36400403269, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871430, 36400403270, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605735, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877880, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1182376737, 1450812193, 0, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450811956, 0, 0, 2275025204, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309100357
]⟩

private def group23_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18056177807911, group23_pathWords41, 3, [0, 3, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group23_pathWords41.checked 18056177807911 = true from checked_of_cells (cells := group23_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w9420, some w994, none, some w13382, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w77, none,
  none, some w426, none, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1093, none, some w91,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w209, some w5523, some w8488, none, some w914,
  some w80, some w982, none, none, some w183, none, none, some w1725, none, some w988, some w85, some w1015,
  none, none, none, some w1269, some w111, some w2537, none, some w362, some w16, some w381, none, none,
  none, none, some w1617, some w168, none, some w1522, some w1226, none, none, none, none, none,
  none, some w1870, some w169, some w1848, none, some w189, none, none, none, none, none, none,
  some w1977, some w2295, some w181, some w2350, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6049, none, some w250, none, some w2532, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372, none, some w6083, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1595
]
private def group23_pathWords42 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 371390555185, 434923674145, 0, 591132976945, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390554420, 0,
  0, 591129704020, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 18630613537, 22606813729, 27182733857, 0, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315234, 0, 0, 27182729634, 0,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 23211909651, 27181881459,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212990772,
  27793170740, 0, 36945753684, 41373890132, 0, 0, 0, 0, 0,
  0, 27810468677, 32373871429, 36400403269, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32650638422, 36896318550, 40922850390, 45486253142, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073201, 0,
  2271560481, 0, 2844210209, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726, 0, 2842895446, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2721339000
]⟩

private def group23_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17781300019767, group23_pathWords42, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group23_pathWords42.checked 17781300019767 = true from checked_of_cells (cells := group23_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1981, none, some w107, some w614, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w426, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w6109, none, some w1586,
  some w418, some w41, none, none, some w17, some w377, some w15, none, none, some w246, none, none,
  none, none, none, some w1269, some w111, some w2537, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w352, some w1388, some w1226, some w2993, none, none, none, none,
  none, some w146, some w21, some w649, none, some w189, none, none, none, none, none, none,
  some w159, some w3666, some w181, some w1003, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2140,
  none, some w149, none, some w1089, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6050, none, some w2162, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w17564
]
private def group23_pathWords43 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434910103345, 0, 591152960545, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591129704020, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27156645681, 0, 36947060001,
  41397146657, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 0,
  36947060034, 0, 0, 0, 0, 0, 18630681107, 23211909651, 27181881459,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32373936724, 36947060004, 41373890132, 45507351124, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36400468549, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936726, 36400468566, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164392993, 0, 1737073441, 0,
  2306233377, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1738158372, 0, 2275029284, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2306019926
]⟩

private def group23_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18056177926807, group23_pathWords43, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group23_pathWords43.checked 18056177926807 = true from checked_of_cells (cells := group23_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w1981, none, some w107, some w614, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w1510, none, some w705, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w15004, none, some w1366,
  some w418, some w41, none, none, some w17, some w377, some w15, none, none, some w246, none, none,
  none, none, none, some w1269, some w111, some w2537, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w2675, some w7919, some w1239, some w8627, none, none, none, none,
  none, some w638, some w21, some w649, none, some w189, none, none, none, none, none, none,
  some w693, some w2295, some w181, some w2350, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2140,
  none, none, none, some w1089, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2162, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group23_pathWords44 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434910103345, 0, 591152960545, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 582407497300, 0, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27181881137, 0, 36899734065,
  41397146657, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 0,
  36947060034, 0, 0, 0, 0, 0, 18630681107, 23211909651, 27181881459,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32651683412, 36896319060, 40922850900, 45486253652, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32651682902, 36896318550, 40922850390, 45486253142, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164392993, 0, 0, 0,
  2306233377, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2275029284, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group23_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18056177928727, group23_pathWords44, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group23_pathWords44.checked 18056177928727 = true from checked_of_cells (cells := group23_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w797, none, some w721, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  none, some w97, none, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1093, none, some w758,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w369, some w14, some w18274, none, some w914,
  some w80, some w982, none, none, some w183, some w377, some w15, some w1550, none, some w988, some w85, some w1015,
  none, none, none, some w1269, some w111, none, none, some w2150, none, none, none, none,
  none, none, some w1617, some w168, none, some w407, some w343, none, none, none, none, none,
  none, some w1870, some w169, some w1848, none, some w1100, none, none, none, none, none, none,
  some w1977, some w11436, some w1175, some w7990, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w250, none, some w2165, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5776, none, some w14831, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1595
]
private def group23_pathWords45 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434926880545, 0, 591149754145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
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
  27793170740, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27810468677, 32373871429, 36400403269, 0, 45507285829, 0, 0, 0,
  0, 0, 0, 32650638422, 36895274070, 40921805910, 45485208662, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2271560481, 0, 2739234593, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2267100246, 0, 2842834006, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2721339000
]⟩

private def group23_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18056177861159, group23_pathWords45, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group23_pathWords45.checked 18056177861159 = true from checked_of_cells (cells := group23_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w24, some w1, some w3, some w78, some w84, none, some w1859, some w110, some w13, none, none,
  none, some w2, none, some w83, none, none, none, some w12, none, none, none, some w25,
  none, some w322, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w488, some w369, some w202, some w2442, none, some w914,
  some w80, some w982, none, none, some w17, some w377, some w203, some w2494, none, some w988, some w85, some w1015,
  none, none, none, some w1269, some w1120, some w7321, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, none, none, none, none, none, none, none,
  none, some w638, some w21, some w649, some w896, none, none, none, none, none, none, none,
  some w693, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w7773, some w149, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5487, none, some w631, none, none, none, none,
  none, none, none, none, none, some w1140
]
private def group23_pathWords46 : PathTable 10 := ⟨#[
  0, 182946518065, 251665994785, 298089816865, 371390559265, 434991899425, 0, 590395750945, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 15728006177, 18630681377, 22675039009, 27187061537, 0, 36899734305,
  40926266145, 45489668897, 0, 0, 15729124674, 18630681362, 22675038994, 27187061522, 0,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 22675038739, 27187061267,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 41390589797, 0, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1417257761, 1737073441, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1738158661, 0, 2309165637, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262
]⟩

private def group23_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18056178057783, group23_pathWords46, 3, [0, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group23_pathWords46.checked 18056178057783 = true from checked_of_cells (cells := group23_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w84, none, some w1859, some w110, some w13, none, none,
  none, some w2, none, some w83, none, none, none, some w12, none, none, none, some w25,
  none, some w322, none, none, none, none, none, none, none, none, some w77, some w490,
  none, some w7000, none, none, none, none, none, none, none, some w66, none, some w967,
  none, none, none, none, none, none, none, none, some w74, some w1093, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w369, some w202, some w2442, none, some w914,
  some w80, some w982, none, none, some w183, some w377, some w203, some w2494, none, some w988, some w85, some w1015,
  none, none, none, some w1269, some w1120, some w7321, none, none, none, none, none, none,
  none, none, some w1617, some w168, some w1322, some w12997, some w10284, none, none, none, none, none,
  none, some w752, some w169, some w1848, some w2299, none, none, none, none, none, none, none,
  some w862, some w9296, some w13120, none, none, none, none, none, none, none, none, some w7923,
  some w167, none, none, none, none, none, none, none, none, none, some w9347, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2110,
  none, some w149, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9991, none, some w3956, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6406
]
private def group23_pathWords47 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434991899425, 0, 590395750945, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  0, 591129695860, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 591129692005, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 18630681377, 22675039009, 27187061537, 0, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315234, 18630681362, 22675038994, 27187061522, 0,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 22675038739, 27187061267,
  0, 0, 0, 0, 0, 0, 0, 0, 23212990772,
  27793170740, 32373871444, 36400403284, 41373881972, 0, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 36400403269, 41373878117, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36400403286, 41373881462, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605959, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881464, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1200202529, 0, 1737073441, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1738154292, 0, 2275025204, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309100374
]⟩

private def group23_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18056178058023, group23_pathWords47, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group23_pathWords47.checked 18056178058023 = true from checked_of_cells (cells := group23_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w24, some w3177, some w3, some w5317, some w84, none, some w1859, some w110, some w13, none, none,
  none, some w2, none, some w83, none, none, none, some w12, none, none, none, some w25,
  none, some w322, none, none, none, none, none, none, none, none, some w77, none,
  some w265, some w4412, none, none, none, none, none, none, none, some w66, none, some w1059,
  none, none, none, none, none, none, none, none, some w74, some w1093, none, none,
  none, none, none, none, none, none, none, some w798, none, none, none, none,
  none, none, none, none, none, none, some w1511, some w32351, none, none, none, none,
  none, none, none, none, none, some w1779, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w25977, some w369, some w202, some w2442, none, some w914,
  some w80, some w982, none, none, some w8470, some w377, some w203, some w2494, none, some w988, some w85, some w1015,
  none, none, none, some w1269, some w1120, some w7321, none, none, none, none, none, none,
  none, none, some w1617, some w168, some w6128, some w1143, none, none, none, none, none, none,
  none, some w1870, some w169, some w1848, some w7948, none, none, none, none, none, none, none,
  some w1977, some w174, none, none, none, none, none, none, none, none, none, some w7924,
  some w7400, none, none, none, none, none, none, none, none, none, some w9348, some w7962,
  none, none, none, none, none, none, none, none, none, some w28994, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w7773, some w149, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w14562, none, some w2111, none, none, none, none,
  none, none, none, none, none, some w17529
]
private def group23_pathWords48 : PathTable 10 := ⟨#[
  0, 182946518065, 233345423905, 298089816865, 370247506465, 434991899425, 0, 590395750945, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 582406452820, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 591129700165, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129699655, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982172280, 696110106520, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696110106505,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14584093217, 18630681377, 22675039009, 27187061537, 0, 36899734305,
  40926266145, 45489668897, 0, 0, 14584088994, 18630681362, 22675038994, 27187061522, 0,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 22675038739, 27187061267,
  0, 0, 0, 0, 0, 0, 0, 0, 23212990772,
  27793170740, 32650638932, 36945606228, 0, 0, 0, 0, 0, 0,
  0, 27810468677, 32373871429, 36400403269, 41373886277, 0, 0, 0, 0,
  0, 0, 0, 32650638422, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945749319, 41373885767, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376175224, 43506881656,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506881657, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1417257761, 1737073441, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1738154821, 0, 2309100357, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275025206
]⟩

private def group23_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18056178061863, group23_pathWords48, 3, [0, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group23_pathWords48.checked 18056178061863 = true from checked_of_cells (cells := group23_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w107, some w614, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, some w25,
  none, some w322, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w426, none, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w202, some w2442, none, some w1366,
  some w418, some w41, none, none, some w17, some w377, some w203, some w2494, none, some w246, none, none,
  none, none, none, some w1269, some w1120, some w7321, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, some w1522, some w1226, none, none, none, none, none,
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
private def group23_pathWords49 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 591152960545, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591129704020, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 22675039009, 27187061537, 0, 36899734065,
  41397146657, 45507564577, 0, 0, 15729124674, 18630681362, 22675038994, 27187061522, 0,
  36947060034, 0, 0, 0, 0, 0, 18630681107, 22675038739, 27187061267,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 36945753684, 41373890132, 0, 0, 0, 0, 0,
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

private def group23_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18056178188823, group23_pathWords49, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group23_pathWords49.checked 18056178188823 = true from checked_of_cells (cells := group23_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w704, some w8670, none, some w1859, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w1162,
  some w265, some w4412, none, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1093, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w369, some w14, some w302, none, some w914,
  some w80, some w982, none, none, some w183, some w377, some w15, some w303, none, some w988, some w85, some w1015,
  none, none, none, some w1269, some w111, some w1121, none, none, none, none, none, none,
  none, none, some w1617, some w12858, some w6128, some w1143, some w11499, none, none, none, none, none,
  none, some w1870, some w169, some w1848, none, none, none, none, none, none, none, none,
  some w1977, some w174, some w2762, none, none, none, none, none, none, none, none, some w1521,
  some w167, none, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9096,
  none, some w8393, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9991, none, some w3956, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w17529
]
private def group23_pathWords50 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361691126305, 426367293985, 0, 590395750945, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  517981943380, 582406452820, 0, 0, 0, 0, 0, 0, 0,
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
  27239522612, 32650638932, 36945606228, 41373886292, 0, 0, 0, 0, 0,
  0, 27810468677, 32373871429, 36400403269, 0, 0, 0, 0, 0,
  0, 0, 0, 32650638422, 36945605718, 41373877622, 0, 0, 0,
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
  0, 0, 0, 0, 0, 2275025206
]⟩

private def group23_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18056178324007, group23_pathWords50, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group23_pathWords50.checked 18056178324007 = true from checked_of_cells (cells := group23_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w24, some w8000, some w15518, some w8004, some w15548, none, none, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w5316,
  some w744, some w5607, none, none, none, none, none, none, none, none, some w77, some w1162,
  none, none, none, none, none, none, none, none, none, some w66, some w1405, some w9453,
  none, none, none, none, none, none, none, none, some w74, some w1093, none, none,
  none, none, none, none, none, none, none, some w8053, none, none, none, none,
  none, none, none, none, none, none, some w8070, some w32335, none, none, none, none,
  none, none, none, none, none, some w8079, none, none, none, none, none, none,
  none, none, none, none, none, none, some w25948, some w18126, some w7312, some w14995, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w26228, some w11294, some w26643, none, none, none, none, none, none,
  none, none, some w1617, some w12858, none, none, none, none, none, none, none, none,
  none, some w1870, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23407, some w23571,
  some w23671, some w23809, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w23545, some w12498, some w23840, none, none,
  none, none, none, none, none, none, some w23773, some w9991, none, none, none, none,
  none, none, none, none, none, some w14562
]
private def group23_pathWords51 : PathTable 10 := ⟨#[
  0, 182946518065, 225040701985, 302116348465, 362514326065, 430965367345, 0, 0, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 302116348435, 362514326035, 430965367315, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 582406452325, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691735, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982045560, 696108079000, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108078985,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 14065048097, 18882271777, 22657145377, 26935335457, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 18882339347, 22657212947, 26935403027,
  0, 0, 0, 0, 0, 0, 0, 0, 23212990772,
  27239522612, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27810468677, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 878156321, 1180146209, 1416075809, 1683462689, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1165599251, 1450811923,
  1702470163, 0, 0, 0, 0, 0, 0, 0, 0,
  1469718836, 1738154292, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1738154821
]⟩

private def group23_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17781300421159, group23_pathWords51, 2, [0, 2, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group23_pathWords51.checked 17781300421159 = true from checked_of_cells (cells := group23_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w30563, some w1363, some w5896, some w38, some w6225, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w15615, some w215, some w15708, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w5633,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w5379, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w5237, none, none, none, some w1366,
  some w79, some w283, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w15150, some w1587, some w1130, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w5563, some w6966,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, some w1089, some w193, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2162, some w3133, some w25665,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w7273, some w427, none, none, none, none, none, none, none, none,
  none, some w2382
]
private def group23_pathWords52 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434910099505, 508218218545, 565483820065, 662372242465,
  702385902625, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 562953811540, 661982312020, 696112477780, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 727865959510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727834698040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630673185, 0, 0, 0, 36899734065,
  40926265905, 43896951841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 35209705044, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40639930680, 45489668664,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  2306233377, 2557891617, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2275029284, 2587391572, 2843226404, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2539995704,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067641
]⟩

private def group23_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18056186184215, group23_pathWords52, 2, [0, 3, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group23_pathWords52.checked 18056186184215 = true from checked_of_cells (cells := group23_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, none, some w1328, none, some w13, none, none,
  none, some w2, none, none, none, some w1559, none, some w12, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w461, none, none, none, none, none, some w4, none, none,
  none, some w3446, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w448, some w2539, some w914,
  some w80, some w982, none, none, some w1898, some w377, some w15, none, some w4151, some w988, some w85, some w1015,
  none, none, none, some w678, some w9219, none, some w2333, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, none, none, some w1746, none, none, none, none,
  none, some w638, some w21, some w649, none, some w1203, none, none, none, none, none, none,
  some w693, some w23, none, some w9385, none, none, none, none, none, none, none, some w1467,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w1505, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, some w12451, none,
  none, none, none, some w250, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1223,
  none, some w7830, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group23_pathWords53 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 0, 581519424145, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 581519517970,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 701188638565, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27793175585, 31763610257, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315090, 18630681362, 23211909906, 0, 31763704082,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630611235, 23211872835, 0,
  31763601827, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 0, 0, 43781748308, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 43824289910, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 843409297, 0, 0, 0, 0,
  2271560481, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271560211, 0, 2843104291, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group23_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919007277623, group23_pathWords53, 3, [0, 2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group23_pathWords53.checked 17919007277623 = true from checked_of_cells (cells := group23_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w704, none, none, some w1733, none, some w13, none, none,
  none, none, none, none, none, some w3308, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w1495, none, none, none, none, some w77, none,
  some w265, some w4412, none, some w5367, none, none, none, none, none, some w66, none, none,
  none, some w8742, none, none, none, none, none, none, some w74, some w1093, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1406, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w3821, some w12809, none, some w3980, some w914,
  some w80, some w982, none, none, some w1898, some w683, some w11293, none, some w5539, some w988, some w85, some w1015,
  none, none, none, some w1269, some w111, none, none, none, none, some w11550, none, none,
  none, none, some w1617, some w168, some w6128, some w1143, none, some w10310, none, none, none, none,
  none, some w1870, some w169, some w1848, none, some w29042, none, none, none, none, none, none,
  some w1977, some w174, none, none, none, none, none, none, none, none, none, some w2811,
  some w167, some w2349, none, none, none, none, none, none, none, none, some w2761, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w17241,
  none, none, none, some w250, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3956, none, some w24969,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6082
]
private def group23_pathWords54 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 361691126305, 0, 0, 581519485585, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 581519481250,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 696213005635, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 582406452820, 0, 696616777300, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 696213005125, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 726154892920, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 18093742625, 22605699617, 0, 31763671697, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315090, 18630611250, 22605695250, 0, 31763667362,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 23211909651, 0,
  0, 0, 0, 43513242947, 0, 0, 0, 0, 23212990772,
  27793170740, 32650638932, 36945606228, 0, 43513312820, 0, 0, 0, 0,
  0, 27810468677, 32373871429, 36400403269, 0, 43513242437, 0, 0, 0,
  0, 0, 0, 32650638422, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36794746215, 41373877607, 45384680807, 0,
  0, 0, 0, 0, 0, 0, 0, 38960125560, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1130863137, 0, 0, 0,
  2271560481, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2275025204, 0, 2719577652, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2836543096
]⟩

private def group23_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17781568328231, group23_pathWords54, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group23_pathWords54.checked 17781568328231 = true from checked_of_cells (cells := group23_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w845, none, some w1044, some w228, some w50, none, none, none, some w25,
  none, some w1527, none, some w1327, some w227, some w56, none, none, none, none, some w27, none,
  none, some w311, none, some w461, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w369, some w14, none, none, none,
  none, none, none, none, some w1740, some w377, some w15, some w14998, some w2444, some w2501, some w124, some w88,
  none, none, none, some w1269, some w111, some w26682, some w2443, some w2758, some w123, some w93, none, none,
  none, none, some w1900, some w82, none, some w2296, some w928, some w1588, none, none, none, none,
  none, some w2019, some w86, some w1978, none, some w1203, none, none, none, none, none, none,
  some w2121, some w90, none, none, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2800, none, none, none, some w4316,
  none, some w4323, none, none, none, none, none, none, none, some w6060, none, some w10064,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2529
]
private def group23_pathWords55 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434890119730, 0, 581519383090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 434890119715, 0,
  581519383075, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630681377, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 15728006162, 18630681362, 23211909906, 27180636722, 31763569202,
  36899733810, 40926265650, 45507564562, 0, 0, 0, 18630681107, 23211909651, 27180636707,
  31763569187, 36899733795, 40926265635, 45507564563, 0, 0, 0, 0, 23212995092,
  27793175060, 0, 36945622612, 41391584852, 43513312852, 0, 0, 0, 0,
  0, 27810537797, 32373940549, 36400472389, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32651744342, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413203, 0,
  0, 0, 2306233363, 0, 2843104275, 0, 0, 0, 0,
  0, 0, 0, 2275029524, 0, 2736879188, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2719241848
]⟩

private def group23_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18056446263823, group23_pathWords55, 3, [2, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group23_pathWords55.checked 18056446263823 = true from checked_of_cells (cells := group23_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, none, some w994, none, some w1733, none, some w13, none, none,
  none, none, none, none, none, some w3308, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w1495, none, none, none, none, some w77, none,
  none, some w426, none, some w5367, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1093, none, some w7498,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1406, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w209, some w5523, some w8488, some w3980, some w914,
  some w80, some w982, none, none, some w1898, some w683, none, some w11317, some w5539, some w988, some w85, some w1015,
  none, none, none, some w1269, some w111, none, none, none, none, some w11550, none, none,
  none, none, some w1617, some w168, none, some w9298, some w1226, some w9390, none, none, none, none,
  none, some w1870, some w169, some w1848, none, some w11551, none, none, none, none, none, none,
  some w1977, some w174, none, some w29041, none, none, none, none, none, none, none, some w2811,
  some w167, some w2349, none, none, none, none, none, none, none, none, some w2761, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6049, none, some w250, none, some w4556, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w24318, none, some w9172, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1595
]
private def group23_pathWords56 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 434923674145, 0, 581519485585, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 581519481250,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 696213005635, 0, 0, 0, 0, 371390554420, 0,
  0, 591129704020, 0, 696616777300, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 696212993110, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 726154892920, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 18630613537, 22606813729, 27182733857, 31763671697, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315090, 18630611250, 0, 27182729490, 31763667362,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 23211909651, 0,
  0, 0, 0, 43513242947, 0, 0, 0, 0, 23212990772,
  27793170740, 0, 36794758740, 41373890132, 45384693332, 0, 0, 0, 0,
  0, 27810468677, 32373871429, 36400403269, 0, 43513312069, 0, 0, 0,
  0, 0, 0, 32650638422, 36945605718, 0, 43513230422, 0, 0,
  0, 0, 0, 0, 0, 36794746215, 41373877607, 45384680807, 0,
  0, 0, 0, 0, 0, 0, 0, 38960125560, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073201, 0,
  2271560481, 0, 2843104305, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2274440278, 0, 2836542550, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2721339000
]⟩

private def group23_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17781568455207, group23_pathWords56, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group23_pathWords56.checked 17781568455207 = true from checked_of_cells (cells := group23_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w9420, none, none, some w807, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w77, none,
  none, none, none, some w419, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1093, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w89, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w150, some w116, some w12824, some w15044, some w1901, some w914,
  some w80, some w982, none, none, some w183, some w121, none, none, none, some w988, some w85, some w1015,
  none, none, none, some w1269, some w111, none, none, some w362, some w16, some w381, none, none,
  none, none, some w156, some w168, none, none, none, some w1036, none, none, none, none,
  none, some w191, some w169, some w1848, none, some w1110, none, none, none, none, none, none,
  some w222, some w3537, none, none, none, none, none, none, none, none, none, some w272,
  some w167, some w187, none, none, none, none, none, none, none, none, some w347, some w8620,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14461, some w4747,
  none, none, none, none, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12470, none, none, none, none,
  none, some w7830, none, none, none, none, none, none, none, none, none, some w14743
]
private def group23_pathWords57 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 371390555185, 0, 0, 581519514145, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 15442793505, 18630611745, 23211881505, 27793171505, 31763700257, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315234, 18630611730, 0, 0, 0,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 23211909651, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23211880740,
  27793170740, 0, 0, 0, 43546867284, 0, 0, 0, 0,
  0, 27792708165, 32373871429, 36400403269, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32366470230, 36393002070, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41373877607, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 45418305144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 964056097, 1164415777, 0, 0, 0,
  0, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164417571, 0,
  0, 0, 0, 0, 2843104291, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2721674836
]⟩

private def group23_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17782373630519, group23_pathWords57, 3, [0, 2, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group23_pathWords57.checked 17782373630519 = true from checked_of_cells (cells := group23_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, none, some w1592, some w614, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w1510, none, some w419, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, some w3979, some w1366,
  some w79, some w41, none, none, some w17, some w121, some w15, none, none, none, none, some w456,
  none, none, none, some w1269, some w111, none, none, some w362, some w16, some w381, none, none,
  none, none, some w156, some w22, some w1481, some w15191, none, some w1036, none, none, none, none,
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
private def group23_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 0, 581519452465, 654820256305,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 582407497300, 0, 696113460820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 31763638577, 36899734065,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  0, 0, 43914847554, 0, 0, 0, 18630681107, 23211909651, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23211880740,
  27793174820, 32366470740, 36393002580, 0, 43546867284, 0, 0, 0, 0,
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

private def group23_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18057251539479, group23_pathWords58, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group23_pathWords58.checked 18057251539479 = true from checked_of_cells (cells := group23_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w137, none, none, some w1859, some w110, some w13, none, none,
  none, some w2, some w136, none, none, none, none, some w12, none, none, none, some w25,
  some w744, none, none, none, none, none, none, none, none, none, some w77, none,
  none, none, none, some w419, none, none, none, none, none, some w66, some w1405, some w9453,
  none, some w5089, none, none, none, none, none, none, some w74, some w1093, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, none, some w116, some w1319, none, none, none,
  none, some w982, none, none, none, some w121, some w1412, none, none, none, none, some w1015,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1617, none, none, none, none, some w1036, none, none, none, none,
  none, none, none, none, none, some w5856, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12448, none, some w4747,
  some w11063, none, none, none, none, some w10091, none, none, none, some w11055, some w23670, none,
  none, none, none, some w11221, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w12499, none, none, none, none, some w1943,
  none, none, none, none, none, none, none, none, none, some w3264
]
private def group23_pathWords59 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 362514326305, 0, 0, 590395750945, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 582406452325, 0, 696113460805, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 0, 18630611745, 22657143585, 0, 0, 0,
  0, 45489668897, 0, 0, 0, 18630611730, 22657143570, 0, 0,
  0, 0, 45489668882, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23212990772,
  0, 0, 0, 0, 43546867284, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 43546867269, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714564657, 0, 1164415777, 1416074017, 0, 0,
  0, 0, 2843099937, 0, 0, 0, 1164415762, 1416074002, 0,
  0, 0, 0, 2843099922, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450811956, 0, 0, 0, 0, 2744677972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2744677957
]⟩

private def group23_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18057251545639, group23_pathWords59, 2, [0, 1, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group23_pathWords59.checked 18057251545639 = true from checked_of_cells (cells := group23_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w3075, some w166, some w3, none, none, none, none, none, some w2469, none, none,
  some w26, some w2, none, none, none, some w5899, some w228, some w579, none, none, none, some w25,
  none, none, none, some w2837, some w227, some w56, none, none, none, none, some w27, none,
  none, none, none, some w419, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w613, none, none, none, none, some w2501, some w124, some w88,
  none, none, none, none, none, none, none, some w2758, some w123, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w17223, none, none, none,
  none, some w2587, some w398, some w2436, none, none, none, none, none, none, none, some w4316,
  some w611, some w4323, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w7800, some w2529, none, none, none, none, none, none, none, none,
  none, some w12641
]
private def group23_pathWords60 : PathTable 10 := ⟨#[
  0, 181353801025, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  696749876545, 0, 0, 251665994770, 298089816850, 0, 0, 0, 590395741090,
  654820250530, 702637560850, 0, 0, 0, 298089816595, 0, 0, 0,
  581519354515, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15442793490, 0, 0, 0, 0,
  36899733810, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 36899733795, 40926265635, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 964056082, 0, 0, 0,
  0, 2306233362, 2557891602, 2843104274, 0, 0, 0, 0, 0,
  0, 0, 2306233363, 2557891603, 2843104275, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2467583608,
  2719241848, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719241849
]⟩

private def group23_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18057251537423, group23_pathWords60, 2, [1, 2, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group23_pathWords60.checked 18057251537423 = true from checked_of_cells (cells := group23_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w1592, some w614, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w419, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1969, some w3979, some w1366,
  some w79, some w41, none, none, some w17, some w121, some w15, none, none, none, none, some w456,
  none, none, none, some w1269, some w111, some w277, none, some w362, some w16, some w381, none, none,
  none, none, some w156, some w22, none, some w1285, some w343, some w1526, none, none, none, none,
  none, some w191, some w21, some w649, none, some w1110, none, none, none, none, none, none,
  some w222, some w3537, none, some w1949, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1089, some w193, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1991, some w427, none, none, none, none, none, none, none, none,
  none, some w2382
]
private def group23_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 581519452465, 654820256305,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 696113460820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181680945, 31763638577, 36899734065,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  0, 0, 43914847554, 0, 0, 0, 18630681107, 23211909651, 27181681059,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36827199060, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36400468549, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32366470230, 36393002070, 0, 43914830934, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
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
  0, 0, 0, 0, 0, 0, 0, 0, 2468632184,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067641
]⟩

private def group23_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18057251602967, group23_pathWords61, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group23_pathWords61.checked 18057251602967 = true from checked_of_cells (cells := group23_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w797, none, some w721, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  none, some w97, none, some w419, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1093, none, some w758,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w116, some w14, some w6902, some w1901, some w914,
  some w80, some w982, none, none, some w183, some w121, some w15, some w1550, none, some w988, some w85, some w1015,
  none, none, none, some w1269, some w111, none, none, some w2150, none, none, none, none,
  none, none, some w1617, some w168, none, some w1285, some w343, some w1526, none, none, none, none,
  none, some w1870, some w169, some w1848, none, some w1100, none, none, none, none, none, none,
  some w1977, some w11436, some w1175, some w7990, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w250, none, some w2165, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5776, none, some w14831, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1595
]
private def group23_pathWords62 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434926880545, 0, 591149754145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591146415700, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 18630611745, 23211909921, 27182860065, 31763700257, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315234, 18630611730, 23211909906, 27182930034, 0,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 23211909651, 0,
  0, 36946011459, 0, 0, 0, 0, 0, 0, 23212990772,
  27793170740, 0, 36827199060, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 27810468677, 32373871429, 36400403269, 0, 45507285829, 0, 0, 0,
  0, 0, 0, 32650638422, 36895274070, 40921805910, 45485208662, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2271560481, 0, 2739234593, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2267100246, 0, 2842834006, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2721339000
]⟩

private def group23_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18057251602983, group23_pathWords62, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group23_pathWords62.checked 18057251602983 = true from checked_of_cells (cells := group23_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w994, none, some w1859, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  none, some w426, none, some w419, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1093, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w116, some w14, some w8488, some w1901, some w914,
  some w80, some w982, none, none, some w183, some w121, some w15, some w1725, none, some w988, some w85, some w1015,
  none, none, none, some w1269, some w111, none, none, none, none, none, none, none,
  none, none, some w1617, some w168, none, some w1522, some w1226, some w1036, none, none, none, none,
  none, some w1870, some w169, some w1848, none, some w1110, none, none, none, none, none, none,
  some w1977, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4747,
  none, none, none, some w250, none, some w4556, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3956, none, some w9155,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1595
]
private def group23_pathWords63 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434923674145, 0, 590395750945, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591129704020, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 18630611745, 23211909921, 27182733857, 31763700257, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315234, 18630611730, 23211909906, 27182729634, 0,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23212990772,
  27793170740, 0, 36945753684, 41373890132, 43546867284, 0, 0, 0, 0,
  0, 27810468677, 32373871429, 36400403269, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32650638422, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164415777, 0, 0, 0,
  2271560481, 0, 2843104305, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2275025204, 0, 2719184468, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2721339000
]⟩

private def group23_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18057251668519, group23_pathWords63, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group23_pathWords63.checked 18057251668519 = true from checked_of_cells (cells := group23_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch71 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group23_seed0, group23_seed1, group23_seed2, group23_seed3, group23_seed4, group23_seed5, group23_seed6, group23_seed7, group23_seed8, group23_seed9, group23_seed10, group23_seed11, group23_seed12, group23_seed13, group23_seed14, group23_seed15, group23_seed16, group23_seed17, group23_seed18, group23_seed19, group23_seed20, group23_seed21, group23_seed22, group23_seed23, group23_seed24, group23_seed25, group23_seed26, group23_seed27, group23_seed28, group23_seed29, group23_seed30, group23_seed31, group23_seed32, group23_seed33, group23_seed34, group23_seed35, group23_seed36, group23_seed37, group23_seed38, group23_seed39, group23_seed40, group23_seed41, group23_seed42, group23_seed43, group23_seed44, group23_seed45, group23_seed46, group23_seed47, group23_seed48, group23_seed49, group23_seed50, group23_seed51, group23_seed52, group23_seed53, group23_seed54, group23_seed55, group23_seed56, group23_seed57, group23_seed58, group23_seed59, group23_seed60, group23_seed61, group23_seed62, group23_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group24_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w84, none, some w1859, some w110, some w13, none, none,
  none, some w2, none, some w83, none, none, none, some w12, none, none, none, some w25,
  none, some w322, none, none, none, none, none, none, none, none, some w77, none,
  none, none, none, some w419, none, none, none, none, none, some w66, none, some w967,
  none, none, none, none, none, none, none, none, some w74, some w1093, none, some w4039,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w116, some w202, some w1216, some w1901, some w914,
  some w80, some w982, none, none, some w183, some w121, some w203, some w1232, none, some w988, some w85, some w1015,
  none, none, none, some w1269, some w1120, some w7321, none, none, none, none, none, none,
  none, none, some w1617, some w168, none, none, none, some w1036, none, none, none, none,
  none, some w1870, some w169, some w1848, some w2299, some w6163, none, none, none, none, none, none,
  some w1977, some w174, none, some w6165, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w14540, none, some w250, none, some w1944, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3957, none, some w12680, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1595
]
private def group24_pathWords0 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434991899425, 0, 590395750945, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 591129692005, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 696113460310, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 18630611745, 22675039009, 27186991905, 31763700257, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315234, 18630611730, 22675038994, 27186991890, 0,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 22675038739, 27187061267,
  0, 0, 0, 0, 0, 0, 0, 0, 23212990772,
  27793170740, 0, 0, 0, 43546867284, 0, 0, 0, 0,
  0, 27810468677, 32373871429, 36400403269, 41373878117, 43507091269, 0, 0, 0,
  0, 0, 0, 32650638422, 36945605718, 0, 43546866774, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699189537, 0,
  2271560481, 0, 2844214049, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309108822, 0, 2744677462, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2721339000
]⟩

private def group24_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18057251799591, group24_pathWords0, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group24_pathWords0.checked 18057251799591 = true from checked_of_cells (cells := group24_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, none, none, some w1859, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w1162,
  none, none, none, some w419, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1093, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w116, some w14, some w302, some w1901, some w914,
  some w80, some w982, none, none, some w183, some w121, some w15, some w303, none, some w988, some w85, some w1015,
  none, none, none, some w1269, some w111, some w1121, none, none, none, none, none, none,
  none, none, some w1617, some w12858, none, none, none, some w1036, none, none, none, none,
  none, some w1870, some w169, some w1848, none, some w1110, none, none, none, none, none, none,
  some w1977, some w174, some w2762, some w5854, none, none, none, none, none, none, none, some w1521,
  some w167, none, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, some w2327, some w8456, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w8435, some w10056, none, none, none, none, none, none, none, none,
  none, some w12639
]
private def group24_pathWords1 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 0, 0, 590395750945, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 18630611745, 23211909921, 27238441761, 31763700257, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315234, 18630611730, 23211909906, 27238441746, 0,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 23211909651, 27238441491,
  0, 0, 0, 0, 0, 0, 0, 0, 23212990772,
  27239522612, 0, 0, 0, 43546867284, 0, 0, 0, 0,
  0, 27810468677, 32373871429, 36400403269, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32650638422, 36945605718, 41373877622, 43507091286, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 2539995937, 2843034401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586002808,
  2719171960, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719171961
]⟩

private def group24_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18057252061735, group24_pathWords1, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group24_pathWords1.checked 18057252061735 = true from checked_of_cells (cells := group24_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w30566, some w627, some w1859, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  none, some w11703, some w62, some w11759, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1093, none, some w32882,
  none, none, none, none, none, none, none, some w81, none, some w325, none, none,
  none, none, none, none, none, none, some w94, some w32879, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w369, none, none, none, some w914,
  some w80, some w982, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w12967, some w584, some w326, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w28432, some w29897,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w23515,
  none, none, none, some w250, some w2327, some w4556, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3956, some w17696, some w25664,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24626, some w1595, none, none, none, none, none, none, none, none,
  none, some w5224
]
private def group24_pathWords2 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434926876705, 508219267105, 590395750945, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 558675621460, 662249698900, 700390667860, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 727864915030, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 727834702120, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630681377, 0, 0, 0, 36899734305,
  40926266145, 45489668897, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 34958046804, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40639934760, 45489668904,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1135179809, 0, 0, 0,
  2271560481, 2539995937, 2843104305, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2275025204, 2586342996, 2843222324, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2539995944,
  2721339000, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2721339001
]⟩

private def group24_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18056181989927, group24_pathWords2, 2, [0, 3, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group24_pathWords2.checked 18056181989927 = true from checked_of_cells (cells := group24_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w24, some w1, some w3, some w78, none, none, some w70, some w110, some w13, none, none,
  none, some w2, none, none, none, some w69, none, some w12, none, none, none, some w25,
  none, none, none, some w255, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w488, some w369, some w1156, some w448, some w320, some w914,
  some w80, some w982, none, none, some w17, some w377, some w1174, none, some w328, some w988, some w85, some w1015,
  none, none, none, some w1269, some w280, none, some w1432, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, none, none, none, none, none, none, none,
  none, some w638, some w21, some w649, none, some w1168, none, none, none, none, none, none,
  some w693, some w23, none, some w918, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, some w2327, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6413, some w427, none, none, none, none, none, none, none, none,
  none, some w2382
]
private def group24_pathWords3 : PathTable 10 := ⟨#[
  0, 182946518065, 251665994785, 298089816865, 371390559265, 0, 0, 581519909665, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  581519909395, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 15728006177, 18630681377, 23211885345, 27793175585, 31764095777, 36899734305,
  40926266145, 45489668897, 0, 0, 15729124674, 18630681362, 23211885330, 0, 31764095762,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 23211885075, 0,
  31764095507, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 2539995937, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586072696,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067641
]⟩

private def group24_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18058325279287, group24_pathWords3, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group24_pathWords3.checked 18058325279287 = true from checked_of_cells (cells := group24_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w704, none, none, some w8048, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, some w255, none, none, none, none, none, none, some w77, none,
  some w265, some w4412, none, none, none, none, none, none, none, some w66, none, some w1326,
  none, some w1934, none, none, none, none, none, none, some w74, some w1093, none, none,
  none, none, none, none, none, none, none, some w81, none, some w2229, none, none,
  none, none, none, none, none, none, some w94, some w32352, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w3821, some w1156, none, some w1444, some w914,
  some w80, some w982, none, none, some w183, none, some w1174, none, some w1465, some w988, some w85, some w1015,
  none, none, none, some w1269, some w111, none, some w1432, some w2542, none, none, none, none,
  none, none, some w1617, some w168, some w6128, some w1143, none, some w19032, none, none, none, none,
  none, some w1870, some w169, some w1848, none, some w28998, none, none, none, none, none, none,
  some w1977, some w174, none, some w2818, none, none, none, none, none, none, none, some w385,
  some w167, some w15373, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w11075, none, none, some w250, none, some w1993, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2111, none, some w4131, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1595
]
private def group24_pathWords4 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 361691126305, 0, 0, 581519909425, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  581519909395, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 582406452820, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 581482752325, 0, 696110254405, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696110107015, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696110107000, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 18093742625, 23211885345, 0, 32367797025, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315234, 0, 23211885330, 0, 32367797010,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 23211909651, 0,
  31764095507, 36344994339, 0, 0, 0, 0, 0, 0, 23212990772,
  27793170740, 32650638932, 36945606228, 0, 43506890900, 0, 0, 0, 0,
  0, 27810468677, 32373871429, 36400403269, 0, 43506891077, 0, 0, 0,
  0, 0, 0, 32650638422, 36945605718, 0, 43506767990, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43543513479, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450787617, 0, 0,
  2271560481, 0, 2839896865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309100357, 0, 2844222277, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2721339000
]⟩

private def group24_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17783447376423, group24_pathWords4, 3, [0, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group24_pathWords4.checked 17783447376423 = true from checked_of_cells (cells := group24_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w137, none, none, some w70, some w110, some w13, none, none,
  none, some w2, some w136, none, none, some w69, none, some w12, none, none, none, some w25,
  some w744, none, none, some w255, none, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, some w1405, some w9453,
  none, some w1151, none, none, none, none, none, none, some w74, some w1093, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, none, none, some w1156, none, none, some w914,
  none, some w982, none, none, none, none, some w1174, none, none, some w988, none, some w1015,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1848, none, some w3683, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w161,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12448, none, none,
  some w11075, none, none, some w250, none, some w10091, none, none, none, none, some w17320, none,
  none, some w1021, none, some w11221, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2111, none, some w5504, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w14734
]
private def group24_pathWords5 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 362514326305, 0, 0, 581519909665, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 581519909650,
  0, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  581519909395, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 582406452325, 0, 696108287845, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 0, 0, 23211885345, 0, 0, 36899734305,
  0, 45489668897, 0, 0, 0, 0, 23211885330, 0, 0,
  36899734290, 0, 45489668882, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 36400403269, 0, 43541694309, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714564657, 0, 0, 1450787617, 0, 0,
  2271560481, 0, 2843099937, 0, 0, 0, 0, 1450787602, 0,
  0, 2271560466, 0, 2843099922, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309100357, 0, 2739504997, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2719172216
]⟩

private def group24_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18058325287463, group24_pathWords5, 2, [0, 1, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group24_pathWords5.checked 18058325287463 = true from checked_of_cells (cells := group24_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w937, some w84, none, some w70, some w110, some w13, none, none,
  none, some w2, none, some w83, none, some w69, none, some w12, none, none, none, some w25,
  none, some w322, none, some w255, none, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, none, some w967,
  none, some w1151, none, none, none, none, none, none, some w74, some w1093, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w369, some w1156, some w2442, some w320, some w914,
  some w80, some w982, none, none, some w183, some w377, some w1174, some w2494, some w328, some w988, some w85, some w1015,
  none, none, none, some w1269, some w8478, some w7321, some w1432, some w2542, none, none, none, none,
  none, none, some w1617, some w168, none, none, none, none, none, none, none, none,
  none, some w1870, some w169, some w1848, some w2299, some w3683, none, none, none, none, none, none,
  some w1977, some w174, none, some w2818, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, some w2327, some w1944, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4318, some w1595, none, none, none, none, none, none, none, none,
  none, some w5224
]
private def group24_pathWords6 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390167585, 434991899425, 0, 581519909665, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 581519909650,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  581519909395, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 591129692005, 0, 696108287845, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 18630681377, 23211885345, 27187061537, 31764095777, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315234, 18630681362, 23211885330, 27187061522, 31764095762,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 23207715347, 27187061267,
  31764095507, 36344994339, 0, 0, 0, 0, 0, 0, 23212990772,
  27793170740, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27810468677, 32373871429, 36400403269, 41373878117, 43541694309, 0, 0, 0,
  0, 0, 0, 32650638422, 36945605718, 0, 43506767990, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 2539995937, 2844214049, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585867384,
  2721339000, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2721339001
]⟩

private def group24_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18058325541415, group24_pathWords6, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group24_pathWords6.checked 18058325541415 = true from checked_of_cells (cells := group24_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, some w70, none, none, none, none,
  some w26, some w2, some w3702, none, none, some w69, some w228, some w50, none, none, none, some w25,
  some w3864, none, none, some w255, some w227, some w56, none, none, none, none, some w27, none,
  none, none, none, some w461, none, none, none, none, none, some w31, none, none,
  none, some w825, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w6586, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w369, some w14, none, some w320, some w4592,
  none, none, none, none, some w1740, some w377, some w15, some w10156, some w328, some w2501, some w124, some w88,
  none, none, none, some w1269, some w111, some w9237, some w1432, some w2758, some w123, some w93, none, none,
  none, none, some w1900, some w82, none, none, none, some w1588, none, none, none, none,
  none, some w2019, some w86, some w1978, none, some w1203, none, none, none, none, none, none,
  some w2121, some w90, none, some w1770, none, none, none, none, none, none, none, some w781,
  some w113, some w10324, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2800, some w12498, none, none, none,
  none, some w4323, none, none, none, none, some w23736, none, none, none, none, some w14740,
  none, none, none, none, none, none, none, none, none, some w14741
]
private def group24_pathWords7 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 581519909665, 0,
  0, 0, 0, 251665994770, 298089816850, 371390157730, 0, 0, 581519909650,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 371390157475, 0, 0,
  581519909395, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700643038840, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630681377, 23211909921, 0, 31764095777, 36344994337,
  0, 0, 0, 0, 15728006162, 18630681362, 23211909906, 27792774050, 31764095762,
  36899733810, 40926265650, 45507564562, 0, 0, 0, 18630681107, 23211909651, 27792773795,
  31764095507, 36899733795, 40926265635, 45507564563, 0, 0, 0, 0, 23212995092,
  27793175060, 0, 0, 0, 43513312852, 0, 0, 0, 0,
  0, 27810537797, 32373940549, 36400472389, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32651744342, 36946711638, 0, 43789883510, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43790189927, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413203, 1450811923,
  0, 0, 0, 0, 2843104275, 0, 0, 0, 0,
  1450811924, 0, 0, 0, 0, 2719577684, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2719582053
]⟩

private def group24_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18058593714703, group24_pathWords7, 3, [2, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group24_pathWords7.checked 18058593714703 = true from checked_of_cells (cells := group24_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, none, none, none, some w8048, none, some w13, none, none,
  none, none, none, none, none, some w3308, none, some w12, none, none, none, some w25,
  none, none, none, some w255, none, some w1495, none, none, none, none, some w77, none,
  none, none, none, some w5367, none, none, none, none, none, some w66, none, none,
  none, some w1151, none, none, none, none, none, none, some w74, some w1093, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1406, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w209, some w1156, none, some w10174, some w914,
  some w80, some w982, none, none, some w1898, some w683, some w1174, none, some w5539, some w988, some w85, some w1015,
  none, none, none, some w1269, some w111, none, some w1432, some w5553, none, some w11550, none, none,
  none, none, some w1617, some w168, none, none, none, some w1588, none, none, none, none,
  none, some w1870, some w169, some w1848, none, some w7966, none, none, none, none, none, none,
  some w1977, some w174, none, some w2818, none, none, none, none, none, none, none, some w2811,
  some w167, some w2349, none, none, none, none, none, none, none, none, some w2761, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, some w12452, none,
  none, none, none, some w250, none, some w4556, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w12569,
  none, some w5795, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1595
]
private def group24_pathWords8 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 0, 0, 581519909425, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 581519481250,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  581519909395, 0, 696213005635, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 696616777300, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 696108287845, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 726154892920, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 18630613537, 23211885345, 0, 31764095537, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315090, 18630611250, 23211885330, 0, 31763667362,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 23211909651, 0,
  31764095507, 36344992035, 0, 43513242947, 0, 0, 0, 0, 23212990772,
  27793170740, 0, 0, 0, 43513312852, 0, 0, 0, 0,
  0, 27810468677, 32373871429, 36400403269, 0, 43538548581, 0, 0, 0,
  0, 0, 0, 32650638422, 36945605718, 0, 43506767990, 0, 0,
  0, 0, 0, 0, 0, 36794746215, 41373877607, 45384680807, 0,
  0, 0, 0, 0, 0, 0, 0, 38960125560, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 878082193, 0, 0, 0, 0,
  2271560481, 0, 2843104305, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271562003, 0, 2844222787, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2721339000
]⟩

private def group24_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17783715807783, group24_pathWords8, 3, [0, 2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group24_pathWords8.checked 17783715807783 = true from checked_of_cells (cells := group24_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w7443, none, none, some w70, some w614, some w117, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, some w25,
  none, none, none, some w255, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w419, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w12876, some w320, some w1323,
  some w79, some w41, none, none, some w17, some w121, some w15, none, some w328, some w1333, none, some w456,
  none, none, none, some w1269, some w280, none, some w1432, some w362, some w16, some w381, none, none,
  none, none, some w156, some w22, none, none, none, some w1036, none, none, none, none,
  none, some w191, some w21, some w649, none, some w1110, none, none, none, none, none, none,
  some w222, some w3537, none, some w918, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1089, some w193, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1991, some w427, none, none, none, none, none, none, none, none,
  none, some w2382
]
private def group24_pathWords9 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390163505, 0, 0, 581519909665, 654820256305,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  581519909395, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792779825, 31764095777, 36344992545,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 31764095762,
  36344992530, 0, 43914847554, 0, 0, 0, 18630681107, 23211885075, 0,
  31764095507, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 43546867284, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36400468549, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32366470230, 36393002070, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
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
  0, 0, 0, 0, 0, 0, 0, 0, 2468632184,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067641
]⟩

private def group24_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18059399021079, group24_pathWords9, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group24_pathWords9.checked 18059399021079 = true from checked_of_cells (cells := group24_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w937, none, none, some w70, some w110, some w13, none, none,
  none, some w2, none, none, none, some w69, none, some w12, none, none, none, some w25,
  none, none, none, some w255, none, none, none, none, none, none, some w77, none,
  none, none, none, some w419, none, none, none, none, none, some w66, none, none,
  none, some w1151, none, none, none, none, none, none, some w74, some w1093, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w4654, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w116, some w1156, some w5812, some w320, some w914,
  some w80, some w982, none, none, some w183, some w121, some w1174, none, some w328, some w988, some w85, some w1015,
  none, none, none, some w1269, some w111, none, some w1432, some w2542, none, none, none, none,
  none, none, some w1617, some w168, none, none, none, some w1036, none, none, none, none,
  none, some w1870, some w169, some w1848, none, some w1110, none, none, none, none, none, none,
  some w1977, some w174, none, some w2818, none, none, none, none, none, none, none, some w385,
  some w167, some w6507, none, none, none, none, none, none, none, none, some w455, some w161,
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
private def group24_pathWords10 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390167585, 0, 0, 581519909665, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  581519909395, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 696108287845, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696113190520, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 18630611745, 23211885345, 27792783905, 31764095777, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315234, 18630611730, 23211885330, 0, 31764095762,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 23211909651, 0,
  31764095507, 36344994339, 0, 0, 0, 0, 0, 0, 23212990772,
  27793170740, 0, 0, 0, 43546867284, 0, 0, 0, 0,
  0, 27810468677, 32373871429, 36400403269, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32650638422, 36945605718, 0, 43506767990, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43507074407, 0,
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

private def group24_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18059399021095, group24_pathWords10, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group24_pathWords10.checked 18059399021095 = true from checked_of_cells (cells := group24_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w24, some w1, some w3, some w78, some w1631, none, some w1392, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w488, some w369, some w14, some w1025, some w3398, some w914,
  some w80, some w982, none, none, some w17, some w377, some w15, some w1043, none, some w988, some w85, some w1015,
  none, none, none, some w1269, some w111, some w368, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w622, some w1284, none, none, none, none, none, none,
  none, some w638, some w21, some w649, none, none, none, none, none, none, none, none,
  some w693, some w23, none, some w1377, none, none, none, none, none, none, none, some w115,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, some w2327, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6413, some w427, none, none, none, none, none, none, none, none,
  none, some w2382
]
private def group24_pathWords11 : PathTable 10 := ⟨#[
  0, 182946518065, 251665994785, 298089816865, 371390559265, 444685629985, 0, 581525189665, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 15728006177, 18630681377, 23211909921, 27792851745, 31769375777, 36899734305,
  40926266145, 45489668897, 0, 0, 15729124674, 18630681362, 23211909906, 27792851730, 0,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 23211909651, 27792851475,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 31769375012, 36345324324, 0, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 0, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 2539995937, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586072696,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067641
]⟩

private def group24_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18060472762935, group24_pathWords11, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group24_pathWords11.checked 18060472762935 = true from checked_of_cells (cells := group24_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w1631, none, some w1859, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  none, some w1092, none, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1093, none, some w1304,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w369, some w14, some w1025, some w4789, some w914,
  some w80, some w982, none, none, some w183, some w377, some w15, some w1043, none, some w988, some w85, some w1015,
  none, none, none, some w1269, some w111, none, none, some w1217, none, none, none, none,
  none, none, some w1617, some w168, some w1791, some w2600, none, none, none, none, none, none,
  none, some w752, some w169, some w1848, none, none, none, none, none, none, none, none,
  some w862, some w9296, none, some w10309, none, none, none, none, none, none, none, some w1053,
  some w167, some w2450, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7766,
  none, some w12530, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4311, none, some w3956, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6406
]
private def group24_pathWords12 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444685629985, 0, 590395750945, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  0, 581525184820, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 696108030070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 18630681377, 23211909921, 27792851745, 32368769569, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315234, 18630681362, 23211909906, 27792851730, 0,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 23211909651, 0,
  0, 36345324051, 0, 0, 0, 0, 0, 0, 23212990772,
  27793170740, 31769370932, 36345324084, 0, 0, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 36400403269, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36400403286, 0, 43506833526, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 43506751879, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164417569, 0, 1737835297, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704599860, 0, 2275025204, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309100374
]⟩

private def group24_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18060472763175, group24_pathWords12, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group24_pathWords12.checked 18060472763175 = true from checked_of_cells (cells := group24_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w704, none, none, some w6559, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w265, some w1092, none, some w6220, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1093, none, some w1304,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w2665, some w12809, some w1025, some w11352, some w914,
  some w80, some w982, none, none, some w183, some w2878, some w4329, some w1043, none, some w988, some w85, some w1015,
  none, none, none, some w1269, some w111, none, none, some w1217, none, none, none, none,
  none, none, some w1617, some w168, some w1791, some w2600, none, some w28999, none, none, none, none,
  none, some w1870, some w169, some w1848, none, some w9366, none, none, none, none, none, none,
  some w1977, some w174, none, some w3169, none, none, none, none, none, none, none, some w385,
  some w167, some w2450, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w23549,
  none, none, none, some w250, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3956, none, some w24992,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17906
]
private def group24_pathWords13 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 361691126305, 0, 0, 581486090785, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 581525184820, 0, 696110254420, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 696108030070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 18681914145, 22605699617, 27792851745, 31730276897, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315234, 18681914130, 22605695394, 27792851730, 0,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 23211909651, 0,
  0, 36345324051, 0, 0, 0, 0, 0, 0, 23212990772,
  27793170740, 31769370932, 36345324084, 0, 43506891092, 0, 0, 0, 0,
  0, 27810468677, 32373871429, 36400403269, 0, 43506890901, 0, 0, 0,
  0, 0, 0, 32650638422, 36945605718, 0, 43541436534, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43506751879, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1167549217, 0, 0, 0,
  2271560481, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2275025204, 0, 2721478996, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2840868472
]⟩

private def group24_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17785594860071, group24_pathWords13, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group24_pathWords13.checked 17785594860071 = true from checked_of_cells (cells := group24_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w3868, none, some w5899, some w228, some w50, none, none, none, some w25,
  none, some w4022, none, some w6206, some w227, some w56, none, none, none, none, some w27, none,
  none, some w689, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w1058, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w369, some w14, none, none, some w350,
  none, none, none, none, some w1740, some w377, some w15, some w1689, some w10187, some w360, some w124, some w88,
  none, none, none, some w1269, some w111, some w1583, some w11375, some w1217, some w123, some w93, none, none,
  none, none, some w1900, some w82, some w1332, some w5554, none, none, none, none, none, none,
  none, some w2019, some w86, some w1978, none, none, none, none, none, none, none, none,
  some w2121, some w90, none, some w5574, none, none, none, none, none, none, none, some w781,
  some w113, some w2172, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12470, none, none, none, some w4316,
  none, none, none, none, none, none, none, none, none, some w6060
]
private def group24_pathWords14 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444685620130, 0, 590395741090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 444685619875, 0,
  590395740835, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 581525189140, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630681377, 23211909921, 0, 0, 36345324321,
  0, 0, 0, 0, 15728006162, 18630681362, 23211909906, 27792851250, 32368759714,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 18630681107, 23211909651, 27792851235,
  32368759459, 36345324051, 40926265635, 45507564563, 0, 0, 0, 0, 23212995092,
  27793175060, 31769375252, 36345324052, 0, 0, 0, 0, 0, 0,
  0, 27810537797, 32373940549, 36400472389, 0, 0, 0, 0, 0,
  0, 0, 0, 32651744342, 36946711638, 0, 43507882102, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43789867399, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164417571, 0,
  0, 0, 2306233363, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2275029524
]⟩

private def group24_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18060472762895, group24_pathWords14, 3, [2, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group24_pathWords14.checked 18060472762895 = true from checked_of_cells (cells := group24_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1981, none, some w107, some w614, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w6111, some w12940, some w350,
  some w418, some w41, none, none, some w17, some w377, some w15, none, none, some w360, none, none,
  none, none, none, some w1269, some w111, some w368, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w3392, some w622, some w2812, some w1226, some w2901, none, none, none, none,
  none, some w638, some w21, some w649, none, some w189, none, none, none, none, none, none,
  some w693, some w2295, some w181, some w2350, none, none, none, none, none, none, none, some w115,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w140, some w2681,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4543, some w193, some w3266, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17621, some w7826, none, none, none, none, none, none, none, none,
  none, some w14737
]
private def group24_pathWords15 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434910103345, 0, 591152960545, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27710280737, 32368765489, 36345324321,
  41397146657, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 0,
  36345324306, 0, 0, 0, 0, 0, 18630681107, 23211909651, 27792851475,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27271835940, 31769375012, 36866306340, 41373890132, 45456240932, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32651682902, 36896318550, 40922850390, 45486253142, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45453808504,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2304144161, 2557891617, 2841015073, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2504135544,
  2840863608, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719184473
]⟩

private def group24_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18060472893975, group24_pathWords15, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group24_pathWords15.checked 18060472893975 = true from checked_of_cells (cells := group24_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w1631, none, some w1859, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w1162,
  none, some w1092, none, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1093, none, some w1304,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w369, some w14, some w1025, some w4789, some w914,
  some w80, some w982, none, none, some w183, some w377, some w15, some w1043, none, some w988, some w85, some w1015,
  none, none, none, some w1269, some w111, some w1121, none, some w1217, none, none, none, none,
  none, none, some w1617, some w8492, some w1791, some w9284, none, none, none, none, none, none,
  none, some w1870, some w169, some w1848, none, none, none, none, none, none, none, none,
  some w1977, some w174, some w2762, some w3169, none, none, none, none, none, none, none, some w1521,
  some w167, some w2450, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, some w2327, some w8456, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w8435, some w10056, none, none, none, none, none, none, none, none,
  none, some w12639
]
private def group24_pathWords16 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444685629985, 0, 590395750945, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 581525184820, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 696108030070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 18630681377, 23211909921, 27792851745, 32368769569, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315234, 18630681362, 23211909906, 27792851730, 0,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 23211909651, 27238441491,
  0, 36345324051, 0, 0, 0, 0, 0, 0, 23212990772,
  27742839092, 31769370932, 36332773684, 0, 0, 0, 0, 0, 0,
  0, 27810468677, 32373871429, 36400403269, 0, 0, 0, 0, 0,
  0, 0, 0, 32650638422, 36945605718, 41373877622, 43541436534, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 43506751879, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 2539995937, 2843034401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586002808,
  2719171960, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719171961
]⟩

private def group24_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18060473287207, group24_pathWords16, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group24_pathWords16.checked 18060473287207 = true from checked_of_cells (cells := group24_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, none, none, none, some w1733, none, some w13, none, none,
  none, none, none, none, none, some w3308, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w1495, none, none, none, none, some w77, none,
  none, some w1092, none, some w5367, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1093, none, some w1304,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1406, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w209, some w1282, some w1025, some w3980, some w914,
  some w80, some w982, none, none, some w1898, some w683, none, some w1043, some w5539, some w988, some w85, some w1015,
  none, none, none, some w1269, some w111, none, none, some w1217, none, some w11550, none, none,
  none, none, some w1617, some w168, some w1791, some w11415, none, some w1588, none, none, none, none,
  none, some w1870, some w169, some w1848, none, some w7966, none, none, none, none, none, none,
  some w1977, some w174, none, some w3169, none, none, none, none, none, none, none, some w2811,
  some w167, some w2349, none, none, none, none, none, none, none, none, some w2761, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7766,
  none, none, none, some w250, none, some w4556, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3956, none, some w14740,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1595
]
private def group24_pathWords17 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 0, 0, 581519485585, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 581519481250,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 696213005635, 0, 0, 0, 0, 371390554420, 0,
  0, 581525184820, 0, 696616777300, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 696108030070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 726154892920, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 18630613537, 23211909681, 27792851745, 31763671697, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315090, 18630611250, 0, 27792851730, 31763667362,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 23211909651, 0,
  0, 36345324051, 0, 43513242947, 0, 0, 0, 0, 23212990772,
  27793170740, 31769370932, 36345287220, 0, 43513312852, 0, 0, 0, 0,
  0, 27810468677, 32373871429, 36400403269, 0, 43538548581, 0, 0, 0,
  0, 0, 0, 32650638422, 36945605718, 0, 43541436534, 0, 0,
  0, 0, 0, 0, 0, 36794746215, 41373877607, 45384680807, 0,
  0, 0, 0, 0, 0, 0, 0, 38960125560, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164417569, 0, 0, 0,
  2271560481, 0, 2843104305, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2275025204, 0, 2719577684, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2721339000
]⟩

private def group24_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17785863291431, group24_pathWords17, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group24_pathWords17.checked 17785863291431 = true from checked_of_cells (cells := group24_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w6547, none, some w1592, some w614, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, some w419, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1233, some w3979, some w350,
  some w79, some w41, none, none, some w17, some w121, some w15, none, none, some w360, none, some w456,
  none, none, none, some w1269, some w111, some w368, none, some w362, some w16, some w381, none, none,
  none, none, some w156, some w22, some w622, some w2336, none, some w1036, none, none, none, none,
  none, some w191, some w21, some w649, none, some w1110, none, none, none, none, none, none,
  some w222, some w3537, none, some w1377, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5492, some w193, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1991, some w427, none, none, none, none, none, none, none, none,
  none, some w2382
]
private def group24_pathWords18 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444685625905, 0, 581519452465, 654820256305,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 696113460820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792851505, 31763638577, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  36345324306, 0, 43914847554, 0, 0, 0, 18630681107, 23211909651, 27792851475,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23211880740,
  27793174820, 31769375012, 36345295140, 0, 43546867284, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36400468549, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32366470230, 36393002070, 0, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271580961, 2557891617, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2468632184,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067641
]⟩

private def group24_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18061546504727, group24_pathWords18, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group24_pathWords18.checked 18061546504727 = true from checked_of_cells (cells := group24_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, none, none, none, some w807, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  none, some w1092, none, some w419, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1093, none, some w1304,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w116, some w1282, some w1025, some w1901, some w914,
  some w80, some w982, none, none, some w183, some w121, none, some w1043, none, some w988, some w85, some w1015,
  none, none, none, some w1269, some w111, none, none, some w1217, none, none, none, none,
  none, none, some w1617, some w168, some w1791, some w2600, none, some w1036, none, none, none, none,
  none, some w1870, some w169, some w1848, none, some w1110, none, none, none, none, none, none,
  some w1977, some w174, none, some w3169, none, none, none, none, none, none, none, some w385,
  some w167, some w2450, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4747,
  none, none, none, some w250, none, some w4556, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3956, none, some w14743,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1595
]
private def group24_pathWords19 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 0, 0, 581519514145, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 581525184820, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 696108030070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 18630611745, 23211909681, 27792851745, 31763700257, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315234, 18630611730, 0, 27792851730, 0,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 23211909651, 0,
  0, 36345324051, 0, 0, 0, 0, 0, 0, 23212990772,
  27793170740, 31769370932, 36345324084, 0, 43546867284, 0, 0, 0, 0,
  0, 27810468677, 32373871429, 36400403269, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32650638422, 36945605718, 0, 43541436534, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43506751879, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164415777, 0, 0, 0,
  2271560481, 0, 2843104305, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2275025204, 0, 2721674836, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2721339000
]⟩

private def group24_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17786668597799, group24_pathWords19, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group24_pathWords19.checked 17786668597799 = true from checked_of_cells (cells := group24_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w937, some w1631, none, some w70, some w110, some w13, none, none,
  none, some w2, none, none, none, some w69, none, some w12, none, none, none, some w25,
  none, none, none, some w255, none, none, none, none, none, none, some w77, none,
  none, some w1092, none, none, none, none, none, none, none, some w66, none, none,
  none, some w1151, none, none, none, none, none, none, some w74, some w1093, none, some w1304,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w8739, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w369, some w1156, some w1025, some w320, some w914,
  some w80, some w982, none, none, some w183, some w377, some w1174, some w1043, some w328, some w988, some w85, some w1015,
  none, none, none, some w1269, some w111, none, some w1432, some w1217, none, none, none, none,
  none, none, some w1617, some w168, some w1791, some w2600, none, none, none, none, none, none,
  none, some w1870, some w169, some w1848, none, some w3683, none, none, none, none, none, none,
  some w1977, some w174, none, some w2818, none, none, none, none, none, none, none, some w385,
  some w167, some w15364, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, none, some w4556, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1595
]
private def group24_pathWords20 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390167585, 444685629985, 0, 581519909665, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  581519909395, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 581525184820, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 696108287845, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 696108030070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108275320, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 18630681377, 23211885345, 27792851745, 31764095777, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315234, 18630681362, 23211885330, 27792851730, 31764095762,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 23211909651, 0,
  31764095507, 36345324051, 0, 0, 0, 0, 0, 0, 23212990772,
  27793170740, 31769370932, 36345324084, 0, 0, 0, 0, 0, 0,
  0, 27810468677, 32373871429, 36400403269, 0, 43541694309, 0, 0, 0,
  0, 0, 0, 32650638422, 36945605718, 0, 43506767990, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43506767207, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 0, 2843104305, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2721339000
]⟩

private def group24_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18062620246567, group24_pathWords20, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group24_pathWords20.checked 18062620246567 = true from checked_of_cells (cells := group24_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w24, some w1, some w3, some w78, none, some w603, some w1859, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w2096, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w488, some w369, some w14, some w448, some w902, some w914,
  some w80, some w982, none, none, some w17, some w377, some w15, none, some w917, some w988, some w85, some w1015,
  none, none, none, some w1269, some w111, none, some w297, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, some w503, none, none, none, none, none, none,
  none, some w638, some w532, some w649, none, none, none, none, none, none, none, none,
  some w693, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1747, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, some w2327, some w1537, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6413, some w427, none, none, none, none, none, none, none, none,
  none, some w2530
]
private def group24_pathWords21 : PathTable 10 := ⟨#[
  0, 182946518065, 251665994785, 298089816865, 371390559265, 0, 517918177825, 590395750945, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386208120, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 15728006177, 18630681377, 23211909921, 27793175585, 32369885985, 36899734305,
  40926266145, 45489668897, 0, 0, 15729124674, 18630681362, 23211909906, 0, 32369885970,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 23211909651, 0,
  32369885715, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 36349554980, 0, 0, 0, 0, 0, 0,
  0, 27810533957, 31837065797, 36400468549, 0, 0, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793082759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 2539995937, 2841985825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586072696,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883625
]⟩

private def group24_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18064767730231, group24_pathWords21, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group24_pathWords21.checked 18064767730231 = true from checked_of_cells (cells := group24_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w704, none, some w603, some w1859, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w265, some w4412, none, none, none, none, none, none, none, some w66, none, some w416,
  none, none, none, none, none, none, none, none, some w74, some w1093, none, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, some w5363, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w369, some w14, none, some w902, some w914,
  some w80, some w982, none, none, some w183, some w377, some w15, none, some w917, some w988, some w85, some w1015,
  none, none, none, some w1269, some w111, none, none, none, none, none, none, none,
  none, none, some w1617, some w168, some w6128, some w1520, none, none, none, none, none, none,
  none, some w1870, some w1480, some w1848, none, none, none, none, none, none, none, none,
  some w1977, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, some w2763, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, some w9129, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3512, some w3956, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4973
]
private def group24_pathWords22 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361691126305, 0, 517918177825, 590395750945, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 582406452820, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 581592814405, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108018040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 18630681377, 23211909921, 0, 32369885985, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315234, 18630681362, 23211909906, 0, 32369885970,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23212990772,
  27793170740, 32650638932, 36349550900, 0, 0, 0, 0, 0, 0,
  0, 27810468677, 31837000517, 36400403269, 0, 0, 0, 0, 0,
  0, 0, 0, 32650638422, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43541424519, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 2036679457,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1989812532, 2275025204, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309100391
]⟩

private def group24_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18064767734311, group24_pathWords22, 3, [0, 3, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group24_pathWords22.checked 18064767734311 = true from checked_of_cells (cells := group24_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w137, none, some w603, some w1859, some w110, some w13, none, none,
  none, some w2, some w136, none, none, none, none, some w12, none, none, none, some w25,
  some w744, none, none, none, none, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, some w1405, some w416,
  none, none, none, none, none, none, none, none, some w74, some w1093, none, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, some w5363, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w369, some w2883, none, some w902, some w914,
  some w80, some w982, none, none, some w183, some w377, some w3825, none, some w917, some w988, some w85, some w1015,
  none, none, none, some w1269, some w11294, none, none, none, none, none, none, none,
  none, none, some w1617, some w168, none, some w1520, none, none, none, none, none, none,
  none, some w1870, some w1480, some w1848, none, none, none, none, none, none, none, none,
  some w1847, some w15193, none, none, none, none, none, none, none, none, none, some w1979,
  some w167, some w8592, none, none, none, none, none, none, none, none, some w2171, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3509, none, some w9129, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w24187, some w2111, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w12586
]
private def group24_pathWords23 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 362514326305, 0, 517918177825, 590395750945, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 581592814405, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108018040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 18630681377, 22657213217, 0, 32369885985, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315234, 18630681362, 22657213202, 0, 32369885970,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 22657212947, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23212990772,
  27793170740, 0, 36349550900, 0, 0, 0, 0, 0, 0,
  0, 27810468677, 31837000517, 36400403269, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871430, 36400403270, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605735, 41373877607, 43506755975, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877880, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416209185, 0, 2036679457,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2040664901, 2309100357, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309108839
]⟩

private def group24_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18064767738407, group24_pathWords23, 3, [0, 4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group24_pathWords23.checked 18064767738407 = true from checked_of_cells (cells := group24_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w994, some w603, some w1859, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  none, some w426, none, some w4863, none, none, none, none, none, some w66, none, some w416,
  none, none, none, none, none, none, none, none, some w74, some w1093, none, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, some w5363, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w2208, some w14, some w8488, some w902, some w914,
  some w80, some w982, none, none, some w183, some w2246, some w15, some w1725, some w917, some w988, some w85, some w1015,
  none, none, none, some w1269, some w111, none, none, none, none, none, none, none,
  none, none, some w1617, some w168, some w7880, some w1520, some w1226, some w19034, none, none, none, none,
  none, some w1870, some w1480, some w1848, none, some w6953, none, none, none, none, none, none,
  some w1977, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, some w2763, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w9129, some w250, none, some w1537, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3958, none, some w2588, none, none, none, none, none, none,
  none, none, none, some w10089
]
private def group24_pathWords24 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434923674145, 517918177825, 590395750945, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591129704020, 0, 696111371860, 0, 0, 0, 0, 0,
  444690731845, 0, 581592814405, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108018040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 18632700705, 23211909921, 27182733857, 32369885985, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315234, 18632700690, 23211909906, 27182729634, 32369885970,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23212990772,
  27793170740, 30889645652, 36349550900, 41373890132, 43506964052, 0, 0, 0, 0,
  0, 27810468677, 31837000517, 36400403269, 0, 43506960741, 0, 0, 0,
  0, 0, 0, 32650638422, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43541424519, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2036679457,
  2271560481, 0, 2841985825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309178727, 0, 2719171943,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2841985912
]⟩

private def group24_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18064767861287, group24_pathWords24, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group24_pathWords24.checked 18064767861287 = true from checked_of_cells (cells := group24_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, none, some w7446, none, some w15630, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, some w322, none, some w1732, none, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, none, some w416,
  none, some w5911, none, none, none, none, none, none, some w74, some w1093, none, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, some w5363, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w209, some w8481, some w2251, some w902, some w914,
  some w80, some w982, none, none, some w183, none, some w8480, none, some w917, some w988, some w85, some w1015,
  none, none, none, some w1269, some w9217, some w7321, some w9248, some w11403, none, none, none, none,
  none, none, some w1617, some w168, none, some w1520, none, none, none, none, none, none,
  none, some w1870, some w1480, some w1848, some w2299, some w28989, none, none, none, none, none, none,
  some w1977, some w174, none, some w11544, none, none, none, none, none, none, none, some w385,
  some w167, some w2763, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, some w11041, none,
  none, some w23937, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1385, none, some w6853,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3957
]
private def group24_pathWords25 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 434991899185, 0, 580985135665, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  580985135635, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 581592814405, 0, 696108157285, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108018040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 18630613537, 23245308705, 27186993697, 32369885985, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315234, 0, 23245308690, 0, 32369885970,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 22672941587, 27187061267,
  31229321747, 36311570979, 0, 0, 0, 0, 0, 0, 23212990772,
  27793170740, 0, 36349550900, 0, 0, 0, 0, 0, 0,
  0, 27810468677, 31837000517, 36400403269, 41373878117, 43506760037, 0, 0, 0,
  0, 0, 0, 32650638422, 36945605718, 0, 43506759830, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43541424519, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 878090785, 0, 0, 1770472225, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1737073171, 0, 2271846931, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309108822
]⟩

private def group24_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17789890085415, group24_pathWords25, 3, [0, 2, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group24_pathWords25.checked 17789890085415 = true from checked_of_cells (cells := group24_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w937, none, some w603, some w70, some w110, some w13, none, none,
  none, some w2, none, none, none, some w69, none, some w12, none, none, none, some w25,
  none, none, none, some w255, none, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, none, some w416,
  none, some w1151, none, none, none, none, none, none, some w74, some w1093, none, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, some w5363, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w369, some w1156, some w5812, some w902, some w914,
  some w80, some w982, none, none, some w183, some w377, some w1174, none, some w917, some w988, some w85, some w1015,
  none, none, none, some w1269, some w111, none, some w1432, some w2542, none, none, none, none,
  none, none, some w1617, some w168, none, some w1520, none, none, none, none, none, none,
  none, some w1870, some w1480, some w1848, none, some w3683, none, none, none, none, none, none,
  some w1977, some w174, none, some w2818, none, none, none, none, none, none, none, some w385,
  some w167, some w2763, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, none, some w1537, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1595
]
private def group24_pathWords26 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390167585, 0, 517918177825, 581519909665, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  581519909395, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 581592814405, 0, 696108287845, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108018040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 18630681377, 23211885345, 27792783905, 32369885985, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315234, 18630681362, 23211885330, 0, 32369885970,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 23211909651, 0,
  31764095507, 36344994339, 0, 0, 0, 0, 0, 0, 23212990772,
  27793170740, 0, 36349550900, 0, 0, 0, 0, 0, 0,
  0, 27810468677, 31837000517, 36400403269, 0, 43541694309, 0, 0, 0,
  0, 0, 0, 32650638422, 36945605718, 0, 43506767990, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43541424519, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 0, 2841985825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2721339000
]⟩

private def group24_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18066915213863, group24_pathWords26, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group24_pathWords26.checked 18066915213863 = true from checked_of_cells (cells := group24_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w1488, some w1, some w1235, some w415, some w1262, none, some w1752, some w152, some w11, none, none,
  some w26, some w1234, some w769, some w1261, none, some w1751, some w151, some w50, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, some w397, none, none, none, none, none, some w1471, none, some w2265,
  none, none, none, none, none, none, none, none, some w1492, none, none, some w457,
  none, none, none, none, none, none, none, some w1493, none, none, none, none,
  none, none, none, none, none, none, some w1530, none, none, none, none, none,
  none, none, none, none, none, some w1563, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w3524, some w2250, some w1764, some w1976, some w290,
  some w3167, some w141, none, none, some w17, some w2249, some w2331, some w2076, some w1975, some w292, some w3290, some w142,
  none, none, none, none, some w1598, some w554, none, none, some w16, some w93, none, none,
  none, none, some w201, some w82, none, none, some w684, some w1276, none, none, none, none,
  none, some w7876, some w2445, some w28138, some w5853, some w739, none, none, none, none, none, none,
  some w7895, some w2602, some w761, some w1434, none, none, none, none, none, none, none, some w8556,
  some w2345, none, none, none, none, none, none, none, none, none, some w8588, some w2347,
  none, none, none, none, none, none, none, none, none, some w8611, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1615, some w8445, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w11197
]
private def group24_pathWords27 : PathTable 10 := ⟨#[
  0, 157463045425, 251665994785, 320385471265, 371390562865, 444690879265, 0, 591167648545, 654820287265,
  728121033265, 0, 0, 251665994770, 320385471250, 371390562610, 444690879250, 0, 591167648530,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 728121029140, 0, 0, 0, 0, 0,
  444690866485, 0, 591164159845, 0, 0, 0, 0, 0, 0,
  0, 0, 517984097110, 0, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591164159335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662533527160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 704931784585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 20024091953, 22726341409, 27793179185, 32374018849, 36344996641,
  41411834657, 45507564321, 0, 0, 15729124674, 20024091954, 22726341394, 27793178930, 32374018834,
  36344996626, 41411834642, 45507564306, 0, 0, 0, 0, 23211910163, 27793179155,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27793178933, 32374006069, 36947703653, 41408345957, 45507354949, 0, 0, 0,
  0, 0, 0, 32374002518, 36947759958, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36947703143, 41408345447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41407436408, 44058236536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44043691913, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2557891346, 2757128978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2753640329
]⟩

private def group24_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451314918175, group24_pathWords27, 3, [1, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group24_pathWords27.checked 18451314918175 = true from checked_of_cells (cells := group24_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w1488, some w1, some w1235, some w592, some w1262, none, some w1752, some w152, some w13, none, none,
  none, some w1234, some w591, some w1261, none, some w1751, some w151, some w12, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w1471, none, some w2265,
  none, none, none, none, none, none, none, none, some w1492, none, none, some w91,
  none, none, none, none, none, none, none, some w1493, none, none, none, none,
  none, none, none, none, none, none, some w1530, none, none, none, none, none,
  none, none, none, none, none, some w1563, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3524, some w2250, some w1142, some w1976, some w290,
  some w80, some w141, none, none, some w17, some w2249, some w2331, some w1128, some w1975, some w292, some w85, some w142,
  none, none, none, none, some w1024, some w554, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, some w162, some w365, none, none, none, none,
  none, some w3529, some w2445, some w6935, some w5853, some w189, none, none, none, none, none, none,
  some w3533, some w2602, some w181, some w523, none, none, none, none, none, none, none, some w4167,
  some w2345, none, none, none, none, none, none, none, none, none, some w4376, some w2347,
  none, none, none, none, none, none, none, none, none, some w4621, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w11068, some w312,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w14558
]
private def group24_pathWords28 : PathTable 10 := ⟨#[
  0, 157463045425, 251665994785, 320385471265, 371390563105, 444690879265, 0, 591167648545, 654820287265,
  728121033505, 0, 0, 0, 320385471250, 371390563090, 444690879250, 0, 591167648530,
  654820287250, 728121033490, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690866485, 0, 591164159845, 0, 0, 0, 0, 0, 0,
  0, 0, 517984097110, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591164159335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662533527160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 704931784585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 20024091953, 22726341409, 27793179425, 32374018849, 36344996641,
  40926266145, 45507564321, 0, 0, 15729124674, 20024091954, 22726341394, 27793179410, 32374018834,
  36344996626, 40926266130, 45507564306, 0, 0, 0, 0, 23211910179, 27793179155,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793179189, 32374006069, 36947769189, 41408345957, 45507351109, 0, 0, 0,
  0, 0, 0, 32374006614, 36947759958, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36947768679, 41408345447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41408484984, 44058236536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44060469129, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1420396338, 1737073426,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073717
]⟩

private def group24_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451314918199, group24_pathWords28, 3, [1, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group24_pathWords28.checked 18451314918199 = true from checked_of_cells (cells := group24_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w19333, some w1, some w3, some w415, some w1927, some w4027, some w1752, some w152, some w11, none, none,
  none, some w2, none, some w1926, none, some w1751, some w151, none, none, none, none, none,
  some w195, none, some w3082, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w705, none, none, none, none, none, some w4, none, some w2265,
  some w3089, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w19701, none, none, none, none,
  none, none, none, none, none, none, some w19821, none, none, none, none, none,
  none, none, none, none, none, some w19893, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6445, some w2250, some w1764, some w5262, some w290,
  some w3167, some w41, none, none, some w17, some w51, some w2331, some w7323, none, some w292, some w3290, none,
  none, none, none, some w4139, some w1024, some w554, some w6473, some w4797, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w266, some w1239, some w4184, none, none, none, none,
  none, some w87, some w21, some w1447, some w6492, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w18746,
  some w18987, none, none, none, none, none, none, none, none, none, some w18988, some w19133,
  none, none, none, none, none, none, none, none, none, some w19134, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w9104, none, none, some w17581, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, some w2068, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w10051
]
private def group24_pathWords29 : PathTable 10 := ⟨#[
  0, 164629153585, 251665994785, 298089816865, 371390562865, 435043201825, 517984313905, 591167648545, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 435043201810, 0, 591167648530,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 517984313875,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 591164159845, 654816918085, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591167627575, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662589019000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 705819654025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 20024091185, 22726341409, 27793179185, 32374019617, 36344996641,
  41411834657, 45507564577, 0, 0, 15729124674, 18630613554, 22726341394, 27190200114, 0,
  36344996626, 41411834642, 0, 0, 0, 0, 20024091155, 23211910179, 27793179155,
  32374019619, 36947976723, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 40922850900, 45507356244, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947059269, 40926067269, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36947976759, 41411813687, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41411814264, 44113728376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44113737609, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450419233, 0, 0,
  2309248545, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 2557678149, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2588021624
]⟩

private def group24_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451314919959, group24_pathWords29, 3, [0, 4, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group24_pathWords29.checked 18451314919959 = true from checked_of_cells (cells := group24_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w15529, some w1927, none, some w1752, some w152, some w11, none, none,
  some w26, some w2, some w15528, some w1926, none, some w1751, some w151, some w50, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w833, some w2265,
  none, some w5634, none, none, none, none, none, none, some w34, none, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, none, some w2250, none, none, none,
  none, some w41, none, none, some w1478, none, some w2331, none, none, none, none, some w88,
  none, none, none, none, some w1598, none, none, none, none, some w445, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w739, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w8377, some w11044, none,
  some w9104, none, none, none, none, some w5507, none, none, some w17222, none, some w23721, none,
  none, none, none, some w8445, none, none, none, none, some w17316, none, none, none,
  none, some w6087, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4761
]
private def group24_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370618692385, 435043201825, 0, 591167648545, 654820287265,
  728121033265, 0, 0, 251665994770, 298089816850, 370618692370, 435043201810, 0, 591167648530,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 591164159845, 0, 728117679205, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 0, 22726341409, 0, 0, 0,
  0, 45507564577, 0, 0, 15729124370, 0, 22726341394, 0, 0,
  0, 0, 45507564562, 0, 0, 0, 0, 23211910163, 0,
  0, 0, 0, 45507559955, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 45507354949, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 615089969, 931767329, 0, 1450419233, 0, 0,
  0, 0, 2757128993, 0, 0, 931767314, 0, 1450419218, 0,
  0, 0, 0, 2757128978, 0, 0, 0, 0, 1447729267,
  0, 0, 0, 0, 2844222483, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844209477
]⟩

private def group24_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451314926111, group24_pathWords30, 2, [0, 1, 2, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group24_pathWords30.checked 18451314926111 = true from checked_of_cells (cells := group24_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w592, some w1927, none, some w1752, some w152, some w13, none, none,
  none, some w2, some w591, some w1926, none, some w1751, some w151, some w12, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w2265,
  none, some w1913, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, none, none, some w2250, some w1142, none, none,
  none, some w1275, none, none, none, none, some w2331, some w1128, none, none, none, some w1349,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w87, none, none, none, some w189, none, none, none, none, none, none,
  none, none, none, some w1487, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w8377, none, none,
  some w9104, some w149, none, none, none, some w5507, none, none, none, none, some w11068, some w312,
  none, none, none, some w8445, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1614, none, none, none, some w1539, none, none,
  none, none, none, none, none, none, none, some w6880
]
private def group24_pathWords31 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390563105, 435043201825, 0, 591167648545, 654820287265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 435043201810, 0, 591167648530,
  654820287250, 728121033490, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591164159845, 0, 728117617765, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 0, 0, 22726341409, 27793179425, 0, 0,
  0, 45507560225, 0, 0, 0, 0, 22726341394, 27793179410, 0,
  0, 0, 45507560210, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 0, 0, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 615089969, 0, 0, 1450419233, 1737073441, 0,
  0, 0, 2757128993, 0, 0, 0, 0, 1420396338, 1737073426,
  0, 0, 0, 2757128978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073477, 0, 0, 0, 2844209733, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209734
]⟩

private def group24_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451314926135, group24_pathWords31, 2, [0, 1, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group24_pathWords31.checked 18451314926135 = true from checked_of_cells (cells := group24_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w1488, some w1, some w1235, some w415, some w1262, none, some w7476, some w152, some w11, none, none,
  some w26, some w1234, some w769, some w1261, none, some w7475, some w151, some w50, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, some w397, none, none, none, none, none, some w1471, none, some w694,
  none, none, none, none, none, none, none, none, some w1492, none, none, some w700,
  none, none, none, none, none, none, none, some w1493, none, none, none, none,
  none, none, none, none, none, none, some w1530, none, none, none, none, none,
  none, none, none, none, none, some w1563, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w3524, some w202, some w1764, some w1976, some w290,
  some w10305, some w1335, none, none, some w17, some w2249, some w203, some w2076, some w1975, some w292, some w10304, some w1348,
  none, none, none, none, some w1598, some w554, none, none, some w16, some w93, none, none,
  none, none, some w201, some w82, none, none, some w684, some w1276, none, none, none, none,
  none, some w7876, some w2445, some w2601, some w1948, some w1675, none, none, none, none, none, none,
  some w7895, some w2602, some w1708, some w7997, none, none, none, none, none, none, none, some w8556,
  some w2345, none, none, none, none, none, none, none, none, none, some w8588, some w2347,
  none, none, none, none, none, none, none, none, none, some w8611, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17666, some w25279, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w3517
]
private def group24_pathWords32 : PathTable 10 := ⟨#[
  0, 157463045425, 251665994785, 320385471265, 371390562865, 444690879265, 0, 591169737505, 654820287265,
  728121033265, 0, 0, 251665994770, 320385471250, 371390562610, 444690879250, 0, 591169737490,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 728121029140, 0, 0, 0, 0, 0,
  444690866485, 0, 591147386725, 0, 0, 0, 0, 0, 0,
  0, 0, 517984097110, 0, 0, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 591164159335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662533527160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 704931784585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 20024091953, 22675039009, 27793179185, 32374018849, 36344996641,
  41413923617, 45507433249, 0, 0, 15729124674, 20024091954, 22675038994, 27793178930, 32374018834,
  36344996626, 41413923602, 45507433234, 0, 0, 0, 0, 23211910163, 27793179155,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27793178933, 32374006069, 36946659173, 41391572837, 45507420469, 0, 0, 0,
  0, 0, 0, 32374002518, 36947759958, 40923960150, 45507416918, 0, 0,
  0, 0, 0, 0, 0, 36947703143, 41408345447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41407436408, 44058236536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44043691913, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2557760274, 2759217938, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736867209
]⟩

private def group24_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451315049247, group24_pathWords32, 3, [1, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group24_pathWords32.checked 18451315049247 = true from checked_of_cells (cells := group24_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w1488, some w1, some w1235, some w592, some w1262, none, some w7476, some w152, some w13, none, none,
  none, some w1234, some w591, some w1261, none, some w7475, some w151, some w12, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w1471, none, some w127,
  none, none, none, none, none, none, none, none, some w1492, none, none, some w700,
  none, none, none, none, none, none, none, some w1493, none, none, none, none,
  none, none, none, none, none, none, some w1530, none, none, none, none, none,
  none, none, none, none, none, some w1563, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3524, some w202, some w1142, some w1976, some w290,
  some w80, some w1335, none, none, some w17, some w2249, some w203, some w1128, some w1975, some w292, some w85, some w1348,
  none, none, none, none, some w1024, some w554, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, some w162, some w365, none, none, none, none,
  none, some w3529, some w2445, some w1066, some w896, some w1675, none, none, none, none, none, none,
  some w3533, some w2602, some w1708, some w2551, none, none, none, none, none, none, none, some w4167,
  some w2345, none, none, none, none, none, none, none, none, none, some w4376, some w2347,
  none, none, none, none, none, none, none, none, none, some w4621, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w5484, some w312,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w14558
]
private def group24_pathWords33 : PathTable 10 := ⟨#[
  0, 157463045425, 251665994785, 320385471265, 371390563105, 444690879265, 0, 591169737505, 654820287265,
  728121033505, 0, 0, 0, 320385471250, 371390563090, 444690879250, 0, 591169737490,
  654820287250, 728121033490, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690866485, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517984097110, 0, 0, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 591164159335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662533527160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 704931784585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 20024091953, 22675039009, 27793179425, 32374018849, 36344996641,
  40926266145, 45507433249, 0, 0, 15729124674, 20024091954, 22675038994, 27793179410, 32374018834,
  36344996626, 40926266130, 45507433234, 0, 0, 0, 0, 23211910179, 27793179155,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793179189, 32374006069, 36946724709, 41390589797, 45507420469, 0, 0, 0,
  0, 0, 0, 32374006614, 36947759958, 40923960150, 45507421014, 0, 0,
  0, 0, 0, 0, 0, 36947768679, 41408345447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41408484984, 44058236536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44060469129, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450484498, 1737073426,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073717
]⟩

private def group24_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451315049271, group24_pathWords33, 3, [1, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group24_pathWords33.checked 18451315049271 = true from checked_of_cells (cells := group24_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w13267, some w740, some w1235, some w13294, some w1262, some w4027, some w7476, some w152, some w4867, none, none,
  none, some w1234, none, some w1261, none, some w7475, some w151, none, none, none, none, none,
  some w11645, none, some w3082, none, none, some w741, none, none, none, none, some w4189, none,
  some w72, none, none, some w4041, none, none, none, none, none, some w3705, none, some w31700,
  some w3089, none, none, none, none, none, none, none, some w13353, none, none, some w2099,
  none, none, none, none, none, none, none, some w186, none, none, none, none,
  none, none, none, none, none, none, some w429, none, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6445, some w202, some w11335, some w1976, some w290,
  some w10305, some w1335, none, none, some w3142, some w2249, some w203, some w4998, some w1975, some w292, some w10304, some w1348,
  none, none, none, some w4139, some w18185, none, some w6473, some w4797, some w2895, some w5300, none, none,
  none, none, some w7313, some w5247, some w582, some w266, some w5566, some w13262, none, none, none, none,
  none, some w6105, some w3984, some w28153, some w28852, some w919, none, none, none, none, none, none,
  some w18506, some w18744, some w5843, some w6969, none, none, none, none, none, none, none, some w2502,
  some w2024, none, none, none, none, none, none, none, none, none, some w2546, some w1769,
  none, none, none, none, none, none, none, none, none, some w2300, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5207, none, none, some w10022, some w4754, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w24287, some w8430, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1966
]
private def group24_pathWords34 : PathTable 10 := ⟨#[
  0, 165232133425, 251665864225, 320385471265, 363621474865, 444690879265, 517984313905, 591169737505, 654820287265,
  728118944305, 0, 0, 0, 320385471250, 0, 444690879250, 0, 591169737490,
  654820287250, 0, 0, 0, 0, 0, 363621474835, 0, 517984313875,
  0, 0, 728118944275, 0, 0, 0, 0, 369924675700, 0,
  517982987860, 0, 0, 728120824660, 0, 0, 0, 0, 0,
  421236672325, 0, 591169724725, 654816918085, 0, 0, 0, 0, 0,
  0, 0, 517984301350, 0, 0, 728118931750, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 20024091185, 22675039009, 27793179953, 32374018849, 36344996641,
  41413923617, 45507433249, 0, 0, 15729116514, 20024091954, 22675038994, 27793179954, 32374018834,
  36344996626, 41413923602, 45507433234, 0, 0, 0, 20024091155, 22726342179, 0,
  32374019619, 36947976723, 40924176915, 45507434019, 0, 0, 0, 0, 23122843764,
  26327292020, 32373941844, 36946650708, 40926057300, 45507552084, 0, 0, 0, 0,
  0, 26368116549, 32373936741, 36948107829, 41413910837, 45507551541, 0, 0, 0,
  0, 0, 0, 32374018854, 36947964198, 40924164390, 45507433254, 0, 0,
  0, 0, 0, 0, 0, 36946732359, 41390597447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391903864, 43774268536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43795171209, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450484513, 0, 0,
  2309247777, 2557760289, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2271361605, 2557878581, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586912376
]⟩

private def group24_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451315051271, group24_pathWords34, 3, [0, 4, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group24_pathWords34.checked 18451315051271 = true from checked_of_cells (cells := group24_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w592, some w84, none, none, some w152, some w13, none, none,
  none, some w2, some w591, some w83, none, none, some w151, some w12, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w127,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w202, some w1142, none, some w290,
  some w80, some w1275, none, none, some w17, some w359, some w203, some w1128, none, some w292, some w85, some w1349,
  none, none, none, none, some w1024, some w554, none, none, some w16, some w445, none, none,
  none, none, some w73, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, some w871, some w896, none, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, some w1813, none, none,
  some w5207, some w149, none, none, none, none, none, none, none, none, some w5484, some w312,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1614
]
private def group24_pathWords35 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390563105, 434991899425, 0, 0, 654820287265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 434991899410, 0, 0,
  654820287250, 728121033490, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 22675039009, 27793179425, 0, 36344996641,
  40926266145, 45507560225, 0, 0, 15729124674, 18916942610, 22675038994, 27793179410, 0,
  36344996626, 40926266130, 45507560210, 0, 0, 0, 0, 23211910179, 27793179155,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650213, 41390589797, 0, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 611883569, 0, 0, 1450484513, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 0, 1450484498, 1737073426,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073477
]⟩

private def group24_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451315057207, group24_pathWords35, 3, [0, 1, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group24_pathWords35.checked 18451315057207 = true from checked_of_cells (cells := group24_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w1488, some w1, some w1235, some w592, some w5063, none, none, some w152, some w13, none, none,
  none, some w1234, some w591, some w5062, none, none, some w151, some w12, none, none, none, none,
  some w195, some w2552, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, some w67, none, none, none, none, none, some w1471, none, none,
  none, none, none, none, none, none, none, none, some w1492, some w11724, none, none,
  none, none, none, none, none, none, none, some w1493, none, none, none, none,
  none, none, none, none, none, none, some w1530, none, none, none, none, none,
  none, none, none, none, none, some w1563, none, none, none, none, none, none,
  none, none, none, none, none, some w12754, some w414, some w11286, some w6454, some w1142, some w1976, some w290,
  some w80, some w973, none, none, some w17, some w11285, some w6453, some w1128, some w1975, some w292, some w85, some w993,
  none, none, none, none, some w5526, some w554, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, some w162, some w1626, none, none, none, none,
  none, some w3529, some w2445, none, none, none, none, none, none, none, none, none,
  some w3533, some w2602, some w18984, none, none, none, none, none, none, none, none, some w13045,
  some w2345, none, none, none, none, none, none, none, none, none, some w13146, some w2347,
  none, none, none, none, none, none, none, none, none, some w13196, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w17284,
  some w3806, some w4312, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3510, some w472, none, none, none, none,
  none, none, none, none, none, some w14558
]
private def group24_pathWords36 : PathTable 10 := ⟨#[
  0, 157463045425, 251665994785, 320385471265, 371390563105, 435815072545, 0, 0, 654820287265,
  728121033505, 0, 0, 0, 320385471250, 371390563090, 435815072530, 0, 0,
  654820287250, 728121033490, 0, 0, 0, 0, 371390562835, 435815072275, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690866485, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517984097110, 591164159350, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591164159335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662533527160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 704931784585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9841440049, 15729120289, 20024087329, 23498212129, 27793179425, 32374018849, 36344996641,
  40926266145, 45507494689, 0, 0, 15729124674, 20024087314, 23498212114, 27793179410, 32374018834,
  36344996626, 40926266130, 45507494674, 0, 0, 0, 0, 23498211859, 27793179155,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 40926261540, 45507490084, 0, 0, 0, 0,
  0, 27793179189, 32374006069, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32374006614, 36947759958, 41408345462, 0, 0, 0,
  0, 0, 0, 0, 0, 36947759959, 41408345447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41408345464, 44058236536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44058236809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1251505457, 1468637985, 1733600033, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1468637988, 1737073444, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073717
]⟩

private def group24_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451315311415, group24_pathWords36, 3, [0, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group24_pathWords36.checked 18451315311415 = true from checked_of_cells (cells := group24_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w1927, none, some w1752, some w152, some w11, none, none,
  some w26, some w2, some w769, some w1926, none, some w1751, some w151, some w50, none, none, none, none,
  some w195, some w2552, none, none, none, some w0, none, none, none, none, some w27, some w782,
  none, none, none, none, none, none, none, none, none, some w31, none, some w2265,
  none, none, none, none, none, none, none, none, some w34, some w11725, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, none, none, some w302, none, none,
  none, some w41, none, none, some w1477, none, none, some w303, none, none, none, some w88,
  none, none, none, none, none, some w554, none, none, none, some w333, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1434, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w8377, some w11044, none,
  none, some w4312, none, none, none, some w5507, none, none, some w17222, none, none, some w7259,
  none, none, none, some w8445, none, none, none, none, none, some w7784, none, none,
  none, some w5794, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17824
]
private def group24_pathWords37 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 435043201825, 0, 591167648545, 654820287265,
  728121033265, 0, 0, 251665994770, 298089816850, 371390562610, 435043201810, 0, 591167648530,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562835, 435815072275, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591164159845, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591164159830, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 0, 0, 27238441761, 0, 0,
  0, 45507564577, 0, 0, 15729120274, 0, 0, 27238441746, 0,
  0, 0, 45507564562, 0, 0, 0, 0, 0, 27793179155,
  0, 0, 0, 45507494419, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 615089969, 931767329, 0, 0, 1733600033, 0,
  0, 0, 2757128993, 0, 0, 931767314, 0, 0, 1733600018,
  0, 0, 0, 2757128978, 0, 0, 0, 0, 0,
  1737073683, 0, 0, 0, 2844218387, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2753640278
]⟩

private def group24_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451315442207, group24_pathWords37, 2, [0, 1, 2, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group24_pathWords37.checked 18451315442207 = true from checked_of_cells (cells := group24_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w592, some w5063, none, some w1752, some w152, some w13, none, none,
  none, some w2, some w591, some w5062, none, some w1751, some w151, some w12, none, none, none, none,
  some w195, some w2552, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, none, none, none, none, none, none, some w4, none, some w2265,
  none, none, none, none, none, none, none, none, some w5, some w11725, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, none, none, some w6454, some w1142, none, some w11453,
  none, none, none, none, none, none, some w6453, some w1128, none, some w11452, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w87, none, some w6935, none, none, none, none, none, none, none, none,
  none, some w23, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w8377, none, none,
  some w3806, some w4312, none, some w250, none, none, none, none, none, none, some w7778, some w7259,
  none, some w1021, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1614, none, some w631, none, none, none, none,
  none, none, none, none, none, some w1372
]
private def group24_pathWords38 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390563105, 435815072545, 0, 591167648545, 654820287265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 435815072530, 0, 591167648530,
  654820287250, 728121033490, 0, 0, 0, 0, 371390562835, 435815072275, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591164159845, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591164159830, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 0, 0, 23498212129, 27793179425, 0, 36947981089,
  0, 0, 0, 0, 0, 0, 23498212114, 27793179410, 0,
  36947981074, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 0, 36947769189, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 615089969, 0, 0, 1468637985, 1733600033, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 1468637970, 1733600018,
  0, 2271560466, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073477, 0, 2309165637, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726
]⟩

private def group24_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451315442231, group24_pathWords38, 2, [0, 1, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group24_pathWords38.checked 18451315442231 = true from checked_of_cells (cells := group24_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w1488, some w13272, some w1235, some w415, some w1262, none, some w1752, none, some w11, none, none,
  none, some w1234, none, some w1261, none, some w1751, none, none, none, none, none, none,
  some w195, some w2552, none, none, none, some w0, none, none, none, none, none, none,
  none, none, none, some w67, none, none, none, none, none, some w1471, none, some w2265,
  none, none, none, none, none, none, none, none, some w1492, some w11725, none, some w91,
  none, none, none, none, none, none, none, some w1493, none, none, none, none,
  none, none, none, none, none, none, some w1530, none, none, none, none, none,
  none, none, none, none, none, some w1563, none, none, none, none, none, none,
  none, none, none, none, none, some w12754, some w25971, some w11286, some w2250, some w26766, some w1976, some w11453,
  some w3167, some w141, none, none, some w12766, some w11285, some w2331, some w4998, some w1975, some w11452, some w3290, some w142,
  none, none, none, none, some w5526, some w554, none, none, some w16, some w333, none, none,
  none, none, none, none, none, none, some w162, some w1626, none, none, none, none,
  none, some w3529, some w2445, some w6935, some w5853, some w189, none, none, none, none, none, none,
  some w3533, some w2602, some w181, some w523, none, none, none, none, none, none, none, some w13045,
  some w2345, none, none, none, none, none, none, none, none, none, some w13146, some w2347,
  none, none, none, none, none, none, none, none, none, some w13196, none, none,
  none, none, none, none, none, none, none, none, none, some w8377, none, none,
  none, some w17383, none, none, none, none, none, none, none, none, none, some w23836
]
private def group24_pathWords39 : PathTable 10 := ⟨#[
  0, 157463045425, 229370340385, 320385471265, 371390562865, 444690879265, 0, 591167648545, 0,
  728121033265, 0, 0, 0, 320385471250, 0, 444690879250, 0, 591167648530,
  0, 0, 0, 0, 0, 0, 371390562835, 435815072275, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690866485, 0, 591164159845, 0, 0, 0, 0, 0, 0,
  0, 0, 517984097110, 591164159830, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591164159335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662533527160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 704931784585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9841440049, 14353540129, 20024087329, 22726341409, 27238442017, 32374018849, 36947981089,
  41411834657, 45507564321, 0, 0, 14335646274, 20024087314, 22726341394, 27793179954, 32374018834,
  36947981074, 41411834642, 45507564306, 0, 0, 0, 0, 23498211859, 27793179155,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 0,
  0, 0, 0, 40926261540, 45507490084, 0, 0, 0, 0,
  0, 27793179189, 32374006069, 36947769189, 41408345957, 45507351109, 0, 0, 0,
  0, 0, 0, 32374006614, 36947759958, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36947759959, 41408345447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41408345464, 44058236536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44058236809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 615089969, 0, 0, 0, 1737073697, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1702402626
]⟩

private def group24_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18176437535511, group24_pathWords39, 3, [0, 1, 5]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group24_pathWords39.checked 18176437535511 = true from checked_of_cells (cells := group24_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w592, some w5063, none, none, some w152, some w13, none, none,
  none, some w2, some w591, some w5062, none, none, some w151, some w12, none, none, none, none,
  some w195, some w2552, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w1560, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, none, some w274, some w6454, some w1142, none, none,
  none, none, none, none, none, some w273, some w6453, some w1128, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w432, some w22, none, none, none, none, none, none, none, none,
  none, some w87, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1813, none, some w2110,
  some w5207, some w4312, none, none, none, none, none, none, none, some w3375, some w5484, some w7259,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3510, some w472, none, none, none, none,
  none, none, none, none, none, some w1614
]
private def group24_pathWords40 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390563105, 435815072545, 0, 0, 654820287265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 435815072530, 0, 0,
  654820287250, 728121033490, 0, 0, 0, 0, 371390562835, 435815072275, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403670, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 0, 18648507169, 23498212129, 27793179425, 0, 0,
  0, 0, 0, 0, 0, 18648507154, 23498212114, 27793179410, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 611883569, 0, 1200202529, 1450484513, 1733600033, 0,
  0, 0, 0, 0, 0, 0, 1200202514, 1450484498, 1733600018,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1468637988, 1737073444, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073477
]⟩

private def group24_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451315573303, group24_pathWords40, 2, [0, 1, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group24_pathWords40.checked 18451315573303 = true from checked_of_cells (cells := group24_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w1488, some w1, some w1235, some w415, some w1262, none, some w7476, some w152, some w11, none, none,
  none, some w1234, none, some w1261, none, some w7475, some w151, none, none, none, none, none,
  some w195, some w2552, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, some w67, none, none, none, none, none, some w1471, none, some w127,
  none, none, none, none, none, none, none, none, some w1492, some w1560, none, some w700,
  none, none, none, none, none, none, none, some w1493, none, none, none, none,
  none, none, none, none, none, none, some w1530, none, none, none, none, none,
  none, none, none, none, none, some w1563, none, none, none, none, none, none,
  none, none, none, none, none, some w12754, some w414, some w11286, some w202, some w302, some w1976, some w28152,
  some w10305, some w1335, none, none, some w17, some w11285, some w203, some w303, some w1975, some w28151, some w10304, some w1348,
  none, none, none, none, some w5526, some w554, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, some w162, some w1626, none, none, none, none,
  none, some w3529, some w2445, some w1066, some w896, some w1675, none, none, none, none, none, none,
  some w3533, some w2602, some w1708, some w2551, none, none, none, none, none, none, none, some w13045,
  some w2345, none, none, none, none, none, none, none, none, none, some w13146, some w2347,
  none, none, none, none, none, none, none, none, none, some w13196, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4754, some w17827, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1842
]
private def group24_pathWords41 : PathTable 10 := ⟨#[
  0, 157463045425, 251665994785, 320385471265, 371390562865, 444690879265, 0, 591169737505, 654820287265,
  728121033265, 0, 0, 0, 320385471250, 0, 444690879250, 0, 591169737490,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 435815072275, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690866485, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517984097110, 591146403670, 0, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 591164159335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662533527160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 704931784585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9841440049, 15729120289, 20024087329, 22675039009, 27238441761, 32374018849, 36948103969,
  41413923617, 45507433249, 0, 0, 15729124674, 20024087314, 22675038994, 27238441746, 32374018834,
  36948103954, 41413923602, 45507433234, 0, 0, 0, 0, 23498211859, 27793179155,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 40926261540, 45507490084, 0, 0, 0, 0,
  0, 27793179189, 32374006069, 36946724709, 41390589797, 45507420469, 0, 0, 0,
  0, 0, 0, 32374006614, 36947759958, 40923960150, 45507421014, 0, 0,
  0, 0, 0, 0, 0, 36947759959, 41408345447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41408345464, 44058236536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44058236809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2557760289, 2759217953, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735884169
]⟩

private def group24_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451315573527, group24_pathWords41, 3, [0, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group24_pathWords41.checked 18451315573527 = true from checked_of_cells (cells := group24_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w1488, some w1, some w1235, some w415, some w1262, some w2180, none, some w2228, some w11, none, none,
  some w26, some w1234, some w769, some w1261, some w2179, none, some w2227, some w50, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, some w397, none, none, none, none, none, some w1471, none, none,
  some w2366, none, none, none, none, none, none, none, some w1492, none, none, none,
  none, none, none, none, none, none, none, some w1493, none, some w408, none, none,
  none, none, none, none, none, none, some w1530, none, none, none, none, none,
  none, none, none, none, none, some w1563, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w3524, some w14, some w3829, some w1976, some w290,
  some w79, some w141, none, none, some w17, some w2249, some w15, some w3828, some w1975, some w292, some w124, some w142,
  none, none, none, none, some w1598, some w554, none, none, some w16, some w93, none, none,
  none, none, some w201, some w82, none, none, some w684, some w1276, none, none, none, none,
  none, some w7876, some w2445, none, some w28828, some w4826, none, none, none, none, none, none,
  some w7895, some w2602, some w6158, some w679, none, none, none, none, none, none, none, some w8556,
  some w2345, some w1357, none, none, none, none, none, none, none, none, some w8588, some w2347,
  none, none, none, none, none, none, none, none, none, some w8611, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17306, some w312,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w7261
]
private def group24_pathWords42 : PathTable 10 := ⟨#[
  0, 157463045425, 251665994785, 320385471265, 371390562865, 444690879265, 508226536225, 0, 662589375265,
  728121033265, 0, 0, 251665994770, 320385471250, 371390562610, 444690879250, 508226536210, 0,
  662589375250, 728121033010, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 728121029140, 0, 0, 0, 0, 0,
  444690866485, 0, 0, 662533539685, 0, 0, 0, 0, 0,
  0, 0, 517984097110, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591164159335, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662533527160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 704931784585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 20024091953, 23211909921, 27190199073, 32374018849, 36344996641,
  40926265905, 45507564321, 0, 0, 15729124674, 20024091954, 23211909906, 27190199058, 32374018834,
  36344996626, 40926265650, 45507564306, 0, 0, 0, 0, 23211910163, 27793179155,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27793178933, 32374006069, 0, 41407448933, 44058249061, 0, 0, 0,
  0, 0, 0, 32374002518, 36947759958, 41408346230, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36947703143, 41408345447, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41407436408, 44058236536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44043691913, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1420395282, 1737073426,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736646981
]⟩

private def group24_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451323175711, group24_pathWords42, 3, [1, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group24_pathWords42.checked 18451323175711 = true from checked_of_cells (cells := group24_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w1488, some w1, some w1235, some w592, some w1262, some w2180, none, some w2228, some w13, none, none,
  none, some w1234, some w591, some w1261, some w2179, none, some w2227, some w12, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w1471, none, none,
  some w2366, none, none, none, none, none, none, none, some w1492, none, none, none,
  none, none, none, none, none, none, none, some w1493, none, some w53, none, none,
  none, none, none, none, none, none, some w1530, none, none, none, none, none,
  none, none, none, none, none, some w1563, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3524, some w14, some w1142, some w1976, some w290,
  some w80, some w141, none, none, some w17, some w2249, some w15, some w1128, some w1975, some w292, some w85, some w142,
  none, none, none, none, some w1024, some w554, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, some w162, some w365, none, none, none, none,
  none, some w3529, some w2445, none, some w6505, some w4826, none, none, none, none, none, none,
  some w3533, some w2602, some w6158, some w192, none, none, none, none, none, none, none, some w4167,
  some w2345, some w619, none, none, none, none, none, none, none, none, some w4376, some w2347,
  none, none, none, none, none, none, none, none, none, some w4621, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1615, some w2207, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w14784
]
private def group24_pathWords43 : PathTable 10 := ⟨#[
  0, 157463045425, 251665994785, 320385471265, 371390563105, 444690879265, 508226536225, 0, 662589375265,
  728121033505, 0, 0, 0, 320385471250, 371390563090, 444690879250, 508226536210, 0,
  662589375250, 728121033490, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690866485, 0, 0, 662533539685, 0, 0, 0, 0, 0,
  0, 0, 517984097110, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591164159335, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662533527160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 704931784585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 20024091953, 23211909921, 27793179425, 32374018849, 36344996641,
  40926266145, 45507564321, 0, 0, 15729124674, 20024091954, 23211909906, 27793179410, 32374018834,
  36344996626, 40926266130, 45507564306, 0, 0, 0, 0, 23211910179, 27793179155,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793179189, 32374006069, 0, 41408497509, 44058249061, 0, 0, 0,
  0, 0, 0, 32374006614, 36947759958, 41408346230, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36947768679, 41408345447, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41408484984, 44058236536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44060469129, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2557891346, 2844222770, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2754963337
]⟩

private def group24_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451323175735, group24_pathWords43, 3, [1, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group24_pathWords43.checked 18451323175735 = true from checked_of_cells (cells := group24_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells44 : List (Option (WordWitness 10)) := [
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
  some w2203, none, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w6862
]
private def group24_pathWords44 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 0, 0, 1416069921, 0, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2587391557
]⟩

private def group24_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451323183639, group24_pathWords44, 3, [0, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group24_pathWords44.checked 18451323183639 = true from checked_of_cells (cells := group24_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w1488, some w1, some w1235, some w415, some w1262, some w132, none, some w13433, some w11, none, none,
  some w26, some w1234, some w769, some w1261, some w131, none, some w13432, some w50, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, some w397, none, none, none, none, none, some w1471, none, none,
  some w650, none, none, none, none, none, none, none, some w1492, none, none, none,
  none, none, none, none, none, none, none, some w1493, none, some w1833, none, none,
  none, none, none, none, none, none, some w1530, none, none, none, none, none,
  none, none, none, none, none, some w1563, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w3524, some w2805, some w245, some w1976, some w290,
  some w79, some w19145, none, none, some w17, some w2249, some w2884, some w258, some w1975, some w292, some w124, some w19144,
  none, none, none, none, some w1598, some w554, none, none, some w16, some w93, none, none,
  none, none, some w201, some w82, none, none, some w684, some w1276, none, none, none, none,
  none, some w7876, some w2445, none, some w4814, some w1542, none, none, none, none, none, none,
  some w7895, some w2602, some w1873, some w3297, none, none, none, none, none, none, none, some w8556,
  some w2984, some w13250, none, none, none, none, none, none, none, none, some w8588, some w2347,
  none, none, none, none, none, none, none, none, none, some w8611, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2065, some w14552,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w17373
]
private def group24_pathWords45 : PathTable 10 := ⟨#[
  0, 157463045425, 251665994785, 320385471265, 371390562865, 444690879265, 508224447265, 0, 662640677665,
  728121033265, 0, 0, 251665994770, 320385471250, 371390562610, 444690879250, 508224447250, 0,
  662640677650, 728121033010, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 728121029140, 0, 0, 0, 0, 0,
  444690866485, 0, 0, 662265169765, 0, 0, 0, 0, 0,
  0, 0, 517984097110, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591164159335, 0, 728066241895, 0, 0,
  0, 0, 0, 0, 0, 0, 662533527160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 704931784585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 20024091953, 23211582241, 27188110113, 32374018849, 36344996641,
  40926265905, 44165387041, 0, 0, 15729124674, 20024091954, 23211582226, 27188110098, 32374018834,
  36344996626, 40926265650, 44165387026, 0, 0, 0, 0, 23211910163, 27793179155,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27793178933, 32374006069, 0, 41390737253, 43789879141, 0, 0, 0,
  0, 0, 0, 32374002518, 36947759958, 41391573110, 45504140118, 0, 0,
  0, 0, 0, 0, 0, 36947703143, 40871474535, 45504083303, 0,
  0, 0, 0, 0, 0, 0, 0, 41407436408, 44058236536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44043691913, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1418306322, 1736725266,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736712501
]⟩

private def group24_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451331564319, group24_pathWords45, 3, [1, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group24_pathWords45.checked 18451331564319 = true from checked_of_cells (cells := group24_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w1488, some w1, some w1235, some w592, some w1262, some w132, none, some w13433, some w13, none, none,
  none, some w1234, some w591, some w1261, some w131, none, some w13432, some w12, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w1471, none, none,
  some w196, none, none, none, none, none, none, none, some w1492, none, none, none,
  none, none, none, none, none, none, none, some w1493, none, some w1833, none, none,
  none, none, none, none, none, none, some w1530, none, none, none, none, none,
  none, none, none, none, none, some w1563, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3524, some w2805, some w1142, some w1976, some w290,
  some w80, some w19145, none, none, some w17, some w2249, some w2884, some w1128, some w1975, some w292, some w85, some w19144,
  none, none, none, none, some w1024, some w554, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, some w162, some w365, none, none, none, none,
  none, some w3529, some w2445, none, some w1484, some w734, none, none, none, none, none, none,
  some w3533, some w2602, some w882, some w3297, none, none, none, none, none, none, none, some w4167,
  some w2984, some w4626, none, none, none, none, none, none, none, none, some w4376, some w2347,
  none, none, none, none, none, none, none, none, none, some w4621, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1615, some w6879, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w14784
]
private def group24_pathWords46 : PathTable 10 := ⟨#[
  0, 157463045425, 251665994785, 320385471265, 371390563105, 444690879265, 508224447265, 0, 662640677665,
  728121033505, 0, 0, 0, 320385471250, 371390563090, 444690879250, 508224447250, 0,
  662640677650, 728121033490, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690866485, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517984097110, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591164159335, 0, 728066241895, 0, 0,
  0, 0, 0, 0, 0, 0, 662533527160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 704931784585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 20024091953, 23211582241, 27793179425, 32374018849, 36344996641,
  40926266145, 44165387041, 0, 0, 15729124674, 20024091954, 23211582226, 27793179410, 32374018834,
  36344996626, 40926266130, 44165387026, 0, 0, 0, 0, 23211910179, 27793179155,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793179189, 32374006069, 0, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32374006614, 36947759958, 41390590070, 45504140118, 0, 0,
  0, 0, 0, 0, 0, 36947768679, 40871474535, 45504148839, 0,
  0, 0, 0, 0, 0, 0, 0, 41408484984, 44058236536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44060469129, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2557891346, 2844021522, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2754963337
]⟩

private def group24_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451331564343, group24_pathWords46, 3, [1, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group24_pathWords46.checked 18451331564343 = true from checked_of_cells (cells := group24_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1301, some w84, some w132, none, some w152, some w11, none, none,
  some w26, some w2, some w1300, some w83, some w131, none, some w151, some w50, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w694,
  some w650, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w2805, some w245, some w1344, some w290,
  some w79, some w41, none, none, some w17, some w51, some w2884, some w258, some w708, some w292, some w124, some w88,
  none, none, none, none, some w1598, some w554, none, none, some w16, some w93, none, none,
  none, none, some w201, some w82, none, none, none, none, none, none, none, none,
  none, some w239, some w86, some w2601, some w1948, some w1542, none, none, none, none, none, none,
  some w232, some w90, some w1873, none, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w5484, none,
  none, none, some w10036, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w17701
]
private def group24_pathWords47 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371322364705, 434991899425, 508224447265, 0, 654820287265,
  728121033265, 0, 0, 251665994770, 298089816850, 371322364690, 434991899410, 508224447250, 0,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 662265169765, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211582241, 27188110113, 31764027953, 36344996641,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211582226, 27188110098, 31764027954,
  36344996626, 40926265650, 45507564562, 0, 0, 0, 0, 23211910163, 27793179155,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946659173, 41391572837, 43789879141, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41391573110, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450484498, 0,
  0, 0, 2557780754, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2586920805
]⟩

private def group24_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451331826207, group24_pathWords47, 3, [1, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group24_pathWords47.checked 18451331826207 = true from checked_of_cells (cells := group24_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w592, some w84, some w132, none, some w152, some w13, none, none,
  none, some w2, some w591, some w83, some w131, none, some w151, some w12, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  some w196, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w2805, some w1142, some w1344, some w290,
  some w80, some w41, none, none, some w17, some w51, some w2884, some w1128, some w708, some w292, some w85, some w204,
  none, none, none, none, some w1024, some w554, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, some w1066, some w896, some w734, none, none, none, none, none, none,
  some w96, some w23, some w882, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4307, none,
  none, none, some w10036, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w8436
]
private def group24_pathWords48 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390563105, 434991899425, 508224447265, 0, 654820287265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 434991899410, 508224447250, 0,
  654820287250, 728121033490, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211582241, 27793179425, 31764027953, 36344996641,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211582226, 27793179410, 31764027954,
  36344996626, 40926266130, 45507564594, 0, 0, 0, 0, 23211910179, 27793179155,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 41390589797, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590070, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450722066, 0,
  0, 0, 2557780754, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2586986341
]⟩

private def group24_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451331826231, group24_pathWords48, 3, [1, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group24_pathWords48.checked 18451331826231 = true from checked_of_cells (cells := group24_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w1488, some w1, some w1235, some w415, some w1262, some w3870, none, some w152, some w11, none, none,
  some w26, some w1234, some w769, some w1261, some w8684, none, some w151, some w50, none, none, none, none,
  some w195, none, some w2511, none, none, some w0, none, none, none, none, some w27, none,
  some w699, none, none, some w397, none, none, none, none, none, some w1471, none, none,
  none, none, none, none, none, none, none, none, some w1492, none, some w11752, none,
  none, none, none, none, none, none, none, some w1493, none, none, none, none,
  none, none, none, none, none, none, some w1530, none, none, none, none, none,
  none, none, none, none, none, some w1563, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w3524, some w14, some w3059, some w1976, some w290,
  some w79, some w141, none, none, some w17, some w2249, some w15, some w3151, some w1975, some w292, some w124, some w142,
  none, none, none, none, some w1598, some w3391, some w12912, none, some w16, some w93, none, none,
  none, none, some w201, some w986, some w2148, none, some w684, some w1276, none, none, none, none,
  none, some w7876, some w2445, none, none, none, none, none, none, none, none, none,
  some w7895, some w2602, some w28827, some w11588, none, none, none, none, none, none, none, some w8556,
  some w2345, none, none, none, none, none, none, none, none, none, some w8588, some w2347,
  none, none, none, none, none, none, none, none, none, some w8611, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3052,
  none, none, some w1615, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6415
]
private def group24_pathWords49 : PathTable 10 := ⟨#[
  0, 157463045425, 251665994785, 320385471265, 371390562865, 444690879265, 508292645425, 0, 654820287265,
  728121033265, 0, 0, 251665994770, 320385471250, 371390562610, 444690879250, 508292645170, 0,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562835, 0, 508292645395,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 0, 728121029140, 0, 0, 0, 0, 0,
  444690866485, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517984097110, 0, 662533527670, 0, 0, 0, 0,
  0, 0, 0, 0, 591164159335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662533527160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 704931784585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 20024091953, 23211909921, 27788616481, 32374018849, 36344996641,
  40926265905, 45507564321, 0, 0, 15729124674, 20024091954, 23211909906, 27788616466, 32374018834,
  36344996626, 40926265650, 45507564306, 0, 0, 0, 0, 23211910163, 27256308243,
  31768290323, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27256304148, 31768290068, 0, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27793178933, 32374006069, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32374002518, 36947759958, 41407436918, 44058237046, 0, 0,
  0, 0, 0, 0, 0, 36947703143, 41408345447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41407436408, 44058236536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44043691913, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1703518994,
  0, 0, 2557891346, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2588021590
]⟩

private def group24_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451348341535, group24_pathWords49, 3, [1, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group24_pathWords49.checked 18451348341535 = true from checked_of_cells (cells := group24_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w1488, some w1, some w1235, some w592, some w1262, some w4848, none, some w152, some w13, none, none,
  none, some w1234, some w591, some w1261, some w4847, none, some w151, some w12, none, none, none, none,
  some w195, none, some w2511, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, some w67, none, none, none, none, none, some w1471, none, none,
  none, none, none, none, none, none, none, none, some w1492, none, some w11752, none,
  none, none, none, none, none, none, none, some w1493, none, none, none, none,
  none, none, none, none, none, none, some w1530, none, none, none, none, none,
  none, none, none, none, none, some w1563, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3524, some w14, some w5807, some w1976, some w290,
  some w80, some w141, none, none, some w17, some w2249, some w15, some w5806, some w1975, some w292, some w85, some w142,
  none, none, none, none, some w1024, some w3391, some w6915, none, some w16, some w92, none, none,
  none, none, some w73, some w406, some w956, none, some w162, some w365, none, none, none, none,
  none, some w3529, some w2445, none, none, none, none, none, none, none, none, none,
  some w3533, some w2602, some w13147, some w11588, none, none, none, none, none, none, none, some w4167,
  some w2345, none, none, none, none, none, none, none, none, none, some w4376, some w2347,
  none, none, none, none, none, none, none, none, none, some w4621, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w5209,
  none, none, some w1615, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6415
]
private def group24_pathWords50 : PathTable 10 := ⟨#[
  0, 157463045425, 251665994785, 320385471265, 371390563105, 444690879265, 508292645665, 0, 654820287265,
  728121033505, 0, 0, 0, 320385471250, 371390563090, 444690879250, 508292645650, 0,
  654820287250, 728121033490, 0, 0, 0, 0, 371390562835, 0, 508292645395,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690866485, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517984097110, 0, 662533527670, 0, 0, 0, 0,
  0, 0, 0, 0, 591164159335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662533527160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 704931784585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 20024091953, 23211909921, 27256308513, 32374018849, 36344996641,
  40926266145, 45507564321, 0, 0, 15729124674, 20024091954, 23211909906, 27256308498, 32374018834,
  36344996626, 40926266130, 45507564306, 0, 0, 0, 0, 23211910179, 27256308243,
  31768290339, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 0, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793179189, 32374006069, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32374006614, 36947759958, 41408485494, 44058237046, 0, 0,
  0, 0, 0, 0, 0, 36947768679, 41408345447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41408484984, 44058236536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44060469129, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1736786706,
  0, 0, 2557891346, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2588021590
]⟩

private def group24_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451348341559, group24_pathWords50, 3, [1, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group24_pathWords50.checked 18451348341559 = true from checked_of_cells (cells := group24_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w960, some w1, some w383, some w415, some w387, some w3870, none, some w152, some w11, none, none,
  some w26, some w382, some w769, some w386, some w8684, none, some w151, some w50, none, none, none, none,
  some w195, none, some w2511, none, none, some w0, none, none, none, none, some w27, none,
  some w699, none, none, none, none, none, none, none, none, some w31, none, some w694,
  none, none, none, none, none, none, none, none, some w34, none, some w5356, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w5355, none, none, none, none, none,
  none, none, none, none, none, some w5631, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w6097, some w202, some w3059, some w2254, some w290,
  some w79, some w41, none, none, some w17, some w3969, some w203, some w3151, some w2253, some w292, some w124, some w88,
  none, none, none, none, some w1598, some w3391, some w12912, none, some w16, some w93, none, none,
  none, none, some w201, some w986, some w2148, none, none, none, none, none, none, none,
  none, some w239, some w86, some w2601, some w1948, none, none, none, none, none, none, none,
  some w232, some w90, some w15323, some w11570, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w13126, some w7974,
  none, none, none, none, none, none, none, none, none, some w10319, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3052,
  none, none, some w11150, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165
]
private def group24_pathWords51 : PathTable 10 := ⟨#[
  0, 156604340785, 251665994785, 306646197025, 371390562865, 443548279585, 508292645425, 0, 654820287265,
  728121033265, 0, 0, 251665994770, 306646197010, 371390562610, 443548279570, 508292645170, 0,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562835, 0, 508292645395,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265165910, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265165400, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637996425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 19165387313, 22675039009, 27788616481, 31231419169, 36344996641,
  40926265905, 45507564577, 0, 0, 15729124674, 19165387314, 22675038994, 27788616466, 31231419154,
  36344996626, 40926265650, 45507564562, 0, 0, 0, 0, 23211910163, 27256308243,
  31768290323, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27256304148, 31768290068, 0, 0, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946659173, 41391572837, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41390733398, 43789875286, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390732888, 43789874776,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776435593, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1703518994,
  0, 0, 2555683602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270
]⟩

private def group24_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451348603423, group24_pathWords51, 3, [1, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group24_pathWords51.checked 18451348603423 = true from checked_of_cells (cells := group24_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w960, some w1, some w383, some w592, some w387, some w4848, none, some w152, some w13, none, none,
  none, some w382, some w591, some w386, some w4847, none, some w151, some w12, none, none, none, none,
  some w195, none, some w2511, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, none, some w559, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w495, none, none, none, none, none,
  none, none, none, none, none, some w887, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6097, some w202, some w5807, some w2254, some w290,
  some w80, some w41, none, none, some w17, some w3969, some w203, some w5806, some w2253, some w292, some w85, some w204,
  none, none, none, none, some w1024, some w3391, some w6915, none, some w16, some w92, none, none,
  none, none, some w73, some w406, some w956, none, none, none, none, none, none, none,
  none, some w87, some w21, some w1066, some w896, none, none, none, none, none, none, none,
  some w96, some w23, some w13130, some w10314, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w5034, some w3854,
  none, none, none, none, none, none, none, none, none, some w4381, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w5209,
  none, none, some w11150, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612
]
private def group24_pathWords52 : PathTable 10 := ⟨#[
  0, 156604340785, 251665994785, 306646197025, 371390563105, 443548279585, 508292645665, 0, 654820287265,
  728121033505, 0, 0, 0, 306646197010, 371390563090, 443548279570, 508292645650, 0,
  654820287250, 728121033490, 0, 0, 0, 0, 371390562835, 0, 508292645395,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249437270, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249436760, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386338185,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 19165387313, 22675039009, 27256308513, 31231419169, 36344996641,
  40926266145, 45507564577, 0, 0, 15729124674, 19165387314, 22675038994, 27256308498, 31231419154,
  36344996626, 40926266130, 45507564594, 0, 0, 0, 0, 23211910179, 27256308243,
  31768290339, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 41390589797, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391781974, 43774146646, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391781464, 43774146136,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793212809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1736786706,
  0, 0, 2555683602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830
]⟩

private def group24_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451348603447, group24_pathWords52, 3, [1, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group24_pathWords52.checked 18451348603447 = true from checked_of_cells (cells := group24_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w1488, some w1, some w1235, some w415, some w1262, some w3870, some w7476, some w152, some w11, none, none,
  none, some w1234, none, some w1261, none, some w7475, some w151, none, none, none, none, none,
  some w195, none, some w2511, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, some w67, none, none, none, none, none, some w1471, none, some w127,
  none, none, none, none, none, none, none, none, some w1492, none, some w559, some w700,
  none, none, none, none, none, none, none, some w1493, none, none, none, none,
  none, none, none, none, none, none, some w495, none, none, none, none, none,
  none, none, none, none, none, some w887, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3524, some w202, some w3059, some w1976, some w290,
  some w10305, some w1335, none, none, some w17, some w2249, some w203, some w3151, some w1975, some w292, some w10304, some w1348,
  none, none, none, none, some w1024, some w3391, some w6915, none, some w16, some w92, none, none,
  none, none, some w73, some w406, some w956, none, some w162, some w365, none, none, none, none,
  none, some w3529, some w2445, some w1066, some w896, some w1675, none, none, none, none, none, none,
  some w3533, some w2602, some w1708, some w2551, none, none, none, none, none, none, none, some w4167,
  some w2345, some w10361, none, none, none, none, none, none, none, none, some w5034, some w3854,
  none, none, none, none, none, none, none, none, none, some w4381, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6415, some w14762, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25244
]
private def group24_pathWords53 : PathTable 10 := ⟨#[
  0, 157463045425, 251665994785, 320385471265, 371390562865, 444690879265, 508292645425, 591169737505, 654820287265,
  728121033265, 0, 0, 0, 320385471250, 0, 444690879250, 0, 591169737490,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 508292645395,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690866485, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517984097110, 0, 662249437270, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 591164159335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249436760, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386338185,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 20024091953, 22675039009, 27788616481, 32374018849, 36344996641,
  41413923617, 45507433249, 0, 0, 15729124674, 20024091954, 22675038994, 27788616466, 32374018834,
  36344996626, 41413923602, 45507433234, 0, 0, 0, 0, 23211910179, 27256308243,
  31768290339, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 0, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793179189, 32374006069, 36946724709, 41390589797, 45507420469, 0, 0, 0,
  0, 0, 0, 32374006614, 36947759958, 40923960150, 45507421014, 0, 0,
  0, 0, 0, 0, 0, 36947768679, 41408345447, 45505253959, 0,
  0, 0, 0, 0, 0, 0, 0, 41391781464, 43774146136,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793212809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2588021590, 2737076310, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2753639817
]⟩

private def group24_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451348603671, group24_pathWords53, 3, [5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group24_pathWords53.checked 18451348603671 = true from checked_of_cells (cells := group24_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, none, some w132, none, some w152, some w11, none, none,
  some w26, some w2, some w769, none, some w131, none, some w151, some w50, none, none, none, none,
  some w195, none, some w2511, none, none, some w0, none, none, none, none, some w27, none,
  some w699, none, none, none, none, none, none, none, none, some w31, none, none,
  some w650, none, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, some w5908, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w2805, some w3059, some w12910, some w290,
  some w79, some w41, none, none, some w17, some w51, some w2884, some w3151, some w12909, some w292, some w124, some w88,
  none, none, none, none, some w1598, some w3391, some w12912, none, some w16, some w93, none, none,
  none, none, some w201, some w986, some w2148, none, none, none, none, none, none, none,
  none, some w239, some w86, none, some w4814, some w1542, none, none, none, none, none, none,
  some w232, some w90, some w10290, some w2081, none, none, none, none, none, none, none, some w268,
  some w113, some w13175, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3260, none, some w11150, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2871
]
private def group24_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 0, 508224447265, 0, 654820287265,
  728121033265, 0, 0, 251665994770, 298089816850, 371390562610, 0, 508224447250, 0,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562835, 0, 508292645395,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265169255, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211582241, 27788616481, 31767962401, 36344996641,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211582226, 27788616466, 31767962386,
  36344996626, 40926265650, 45507564562, 0, 0, 0, 0, 23211910163, 27256308243,
  31768290323, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27256304148, 31768290068, 0, 0, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 41390737253, 43789879141, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41391573078, 43789867126, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43789878631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1985258258, 0, 2555683602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586920295
]⟩

private def group24_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451365118495, group24_pathWords54, 3, [1, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group24_pathWords54.checked 18451365118495 = true from checked_of_cells (cells := group24_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w592, none, some w4848, none, some w152, some w13, none, none,
  none, some w2, some w591, none, some w4847, none, some w151, some w12, none, none, none, none,
  some w195, none, some w2511, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, none, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w2617, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w2805, some w5807, some w12910, some w290,
  some w80, some w41, none, none, some w17, some w51, some w2884, some w5806, some w12909, some w292, some w85, some w204,
  none, none, none, none, some w1024, some w3391, some w6915, none, some w16, some w92, none, none,
  none, none, some w73, some w406, some w956, none, none, none, none, none, none, none,
  none, some w87, some w21, none, some w1484, some w734, none, none, none, none, none, none,
  some w96, some w23, some w4608, some w1069, none, none, none, none, none, none, none, some w115,
  some w35, some w7413, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4750, none, some w612, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group24_pathWords55 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390563105, 0, 508292645665, 0, 654820287265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 0, 508292645650, 0,
  654820287250, 728121033490, 0, 0, 0, 0, 371390562835, 0, 508292645395,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249440615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211582241, 27256308513, 31767962401, 36344996641,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211582226, 27256308498, 31767962386,
  36344996626, 40926266130, 45507564594, 0, 0, 0, 0, 23211910179, 27256308243,
  31768290339, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590038, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774149991, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371862, 0, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group24_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451365118519, group24_pathWords55, 3, [5, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group24_pathWords55.checked 18451365118519 = true from checked_of_cells (cells := group24_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, none, some w152, some w11, none, none,
  some w26, some w2, some w136, none, none, none, some w151, some w50, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w944, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w2535, some w1764, some w3399, some w290,
  some w3849, some w41, none, none, some w1570, some w349, some w2592, some w2076, some w3664, some w292, some w3848, some w88,
  none, none, none, none, some w4991, some w554, some w5255, none, some w16, some w392, none, none,
  none, none, some w1687, some w82, some w1672, none, none, none, none, none, none, none,
  none, some w1816, some w86, some w2339, none, none, none, none, none, none, none, none,
  some w1420, some w90, none, none, none, none, none, none, none, none, none, some w1645,
  some w113, some w2452, none, none, none, none, none, none, none, none, some w1576, some w114,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, some w6043, none, none,
  none, none, none, none, none, some w1918, none, none, none, none, none, none,
  none, none, none, some w4324
]
private def group24_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 0, 654820287265,
  728121033265, 0, 0, 251665994770, 298089816850, 362514326290, 0, 0, 0,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 22658261793, 27793179185, 32318464801, 36344996641,
  40908399393, 45507564577, 0, 0, 15729054738, 18631729938, 22658261778, 27793178930, 32318464786,
  36344996626, 40908399378, 45507564562, 0, 0, 0, 0, 23229776403, 27793179155,
  31819710995, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772308,
  27793175060, 31819706900, 0, 0, 0, 0, 0, 0, 0,
  0, 28078973253, 32373940549, 36946711653, 0, 0, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 41391572327, 43789866631, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 610834993, 0, 0, 0, 0, 0,
  0, 0, 2844152865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2844152850
]⟩

private def group24_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451381903903, group24_pathWords56, 3, [0, 1, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group24_pathWords56.checked 18451381903903 = true from checked_of_cells (cells := group24_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w592, none, none, none, some w152, some w13, none, none,
  none, some w2, some w591, none, none, none, some w151, some w12, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w7860, some w1142, some w7885, some w290,
  some w80, some w1334, none, none, some w17, some w349, some w7316, some w1128, some w7348, some w292, some w85, some w1358,
  none, none, none, none, some w4991, some w554, some w5255, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, none, none, none, none, none, none,
  none, some w671, some w21, some w871, none, none, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, some w6043, none, none,
  some w1640, none, none, none, none, none, none, none, none, none, some w4310
]
private def group24_pathWords57 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390563105, 0, 0, 0, 654820287265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 0, 0, 0,
  654820287250, 728121033490, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23229776673, 27793179425, 31819711265, 36344996641,
  40926266145, 45506446113, 0, 0, 15729124674, 18631729938, 23229776658, 27793179410, 31819711250,
  36344996626, 40926266130, 45506446098, 0, 0, 0, 0, 23229776403, 27793179155,
  31819710995, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 0, 0, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 36946650213, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 610834993, 0, 0, 1451860769, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1451860754
]⟩

private def group24_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451381903927, group24_pathWords57, 3, [0, 1, 4]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group24_pathWords57.checked 18451381903927 = true from checked_of_cells (cells := group24_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w13267, some w30144, some w1235, some w13294, some w1262, some w4027, some w2559, some w152, some w5094, none, none,
  none, some w1234, none, some w1261, none, none, some w151, none, none, none, none, none,
  some w11645, none, some w3082, some w1956, none, some w5093, none, none, none, none, some w5320, none,
  some w72, some w9448, none, some w4041, none, none, none, none, none, some w5325, none, none,
  some w3089, none, none, none, none, none, none, none, some w13353, none, none, some w8749,
  none, none, none, none, none, none, none, some w15653, none, none, none, none,
  none, none, none, none, none, none, some w15697, none, none, none, none, none,
  none, none, none, none, none, some w15728, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6445, some w14, some w11335, some w1976, some w290,
  some w2985, some w141, none, none, some w25965, some w2249, some w15, some w4998, some w1975, some w292, some w1201, some w142,
  none, none, none, some w4139, some w18185, none, some w2808, some w4797, none, some w7981, none, none,
  none, none, some w6102, some w9235, some w582, some w27737, some w5566, some w13262, none, none, none, none,
  none, some w6113, some w5818, some w5552, some w6492, some w919, none, none, none, none, none, none,
  some w18506, some w18744, none, some w19132, none, none, none, none, none, none, none, some w28144,
  some w28839, some w13197, none, none, none, none, none, none, none, none, some w28840, some w29437,
  none, none, none, none, none, none, none, none, none, some w29440, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w14507,
  none, none, some w1814, some w10022, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w24121, some w24286, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230
]
private def group24_pathWords58 : PathTable 10 := ⟨#[
  0, 165232133425, 228884772385, 320385471265, 363621474865, 444690879265, 517984313905, 581519970865, 654820287265,
  705825378865, 0, 0, 0, 320385471250, 0, 444690879250, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 363621474835, 0, 517984313875,
  581519970835, 0, 705825378835, 0, 0, 0, 0, 371390026660, 0,
  517982987860, 581518305700, 0, 728120824660, 0, 0, 0, 0, 0,
  444682287685, 0, 0, 654816918085, 0, 0, 0, 0, 0,
  0, 0, 517984301350, 0, 0, 705768364150, 0, 0, 0,
  0, 0, 0, 0, 591167427175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662585812600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 705768351625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 20024091185, 23211909921, 27793179953, 32374018849, 36344996641,
  40926267953, 45507564321, 0, 0, 14305298274, 20024091954, 23211909906, 27793179954, 32374018834,
  36344996626, 40926267954, 45507564306, 0, 0, 0, 20024091155, 22726342179, 0,
  31764156947, 36947976723, 0, 44114086179, 0, 0, 0, 0, 23211877284,
  27792642900, 32373941844, 36342178644, 40926057300, 45507552084, 0, 0, 0, 0,
  0, 27792652869, 32365427269, 36341627461, 40926067269, 45507551541, 0, 0, 0,
  0, 0, 0, 32374018854, 36947964198, 0, 44110616694, 0, 0,
  0, 0, 0, 0, 0, 36947964519, 41411613287, 44110522759, 0,
  0, 0, 0, 0, 0, 0, 0, 41411618424, 44110521976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44110604169, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1251505697, 0, 0, 1985258273,
  2309247777, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2022839124, 2271351636, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671
]⟩

private def group24_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451851660039, group24_pathWords58, 3, [0, 3, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group24_pathWords58.checked 18451851660039 = true from checked_of_cells (cells := group24_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w1774, some w5312, some w1235, none, some w1262, none, some w7476, some w152, some w5094, none, none,
  none, some w1234, none, some w1261, none, some w7475, some w151, none, none, none, none, none,
  none, none, none, some w1956, none, some w5093, none, none, none, none, some w5320, none,
  none, some w9448, none, some w135, none, none, none, none, none, some w5325, none, some w11710,
  none, none, none, none, none, none, none, none, some w5332, some w31349, none, some w32670,
  none, none, none, none, none, none, none, some w5340, none, none, none, none,
  none, none, none, none, none, none, some w5625, some w32669, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w25879, some w25966, some w18135, some w202, some w18317, some w1976, some w290,
  some w10305, some w1335, none, none, some w5796, some w2249, some w203, some w4998, some w1975, some w292, some w10304, some w1348,
  none, none, none, some w134, some w11299, some w1311, some w2808, some w4791, none, some w7981, none, none,
  none, none, some w6102, some w9235, some w12907, some w18661, none, some w474, none, none, none, none,
  none, some w26825, some w5818, some w27693, some w13068, some w29478, none, none, none, none, none, none,
  some w27114, some w27694, none, some w29479, none, none, none, none, none, none, none, some w6134,
  some w5278, some w13197, none, none, none, none, none, none, none, none, some w6142, some w11596,
  none, none, none, none, none, none, none, none, none, some w29475, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w14645, none, some w25488, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17876
]
private def group24_pathWords59 : PathTable 10 := ⟨#[
  0, 178365221425, 250272516385, 320385471265, 0, 444690879265, 0, 591169737505, 654820287265,
  705825378865, 0, 0, 0, 320385471250, 0, 444690879250, 0, 591169737490,
  654820287250, 0, 0, 0, 0, 0, 0, 0, 0,
  581519970835, 0, 705825378835, 0, 0, 0, 0, 371390026660, 0,
  0, 581518305700, 0, 700391650900, 0, 0, 0, 0, 0,
  444682287685, 0, 588967987045, 0, 0, 0, 0, 0, 0,
  0, 0, 517846836310, 581071672150, 0, 706397475670, 0, 0, 0,
  0, 0, 0, 0, 588967986535, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 627394762360, 706359792280, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11178304817, 14335387937, 19165063457, 22675039009, 27721443617, 32374018849, 36344996641,
  41413923617, 45507433249, 0, 0, 15642032274, 20024091954, 22675038994, 27793179954, 32374018834,
  36344996626, 41413923602, 45507433234, 0, 0, 0, 18630611475, 23207776787, 27186991635,
  31764156947, 36344998179, 0, 44114086179, 0, 0, 0, 0, 23211877284,
  27792642900, 31762491812, 36810479220, 0, 43798525524, 0, 0, 0, 0,
  0, 27727044917, 32365427269, 36316979509, 39212173157, 44149842229, 0, 0, 0,
  0, 0, 0, 31315858262, 36316980054, 0, 44149842774, 0, 0,
  0, 0, 0, 0, 0, 36813030759, 39212172647, 44110522759, 0,
  0, 0, 0, 0, 0, 0, 0, 39252678264, 45400413304,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44147487017, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2300814422, 0, 2837664886, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837664888
]⟩

private def group24_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451851920135, group24_pathWords59, 3, [5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group24_pathWords59.checked 18451851920135 = true from checked_of_cells (cells := group24_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w1774, some w740, some w3, some w13294, some w84, some w4027, some w2559, some w152, some w4867, none, none,
  none, some w2, none, some w83, none, none, some w151, none, none, none, none, none,
  some w11645, none, some w3082, some w1956, none, some w741, none, none, none, none, some w4189, none,
  some w72, none, none, some w135, none, none, none, none, none, some w3705, none, some w252,
  some w3089, none, none, none, none, none, none, none, some w5332, none, none, some w1254,
  none, none, none, none, none, none, none, some w186, none, none, none, none,
  none, none, none, none, none, none, some w429, none, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6445, some w202, some w3149, some w5262, some w290,
  some w6147, some w4831, none, none, some w3142, some w51, some w203, some w692, none, some w292, some w1201, none,
  none, none, none, some w4139, some w11299, some w1311, some w2808, some w4797, some w2895, some w5300, none, none,
  none, none, some w7313, some w5247, some w582, some w266, some w6940, some w474, none, none, none, none,
  none, some w6105, some w5818, some w4358, some w3679, some w2217, none, none, none, none, none, none,
  some w6469, some w7915, some w28585, some w2082, none, none, none, none, none, none, none, some w2502,
  some w2024, none, none, none, none, none, none, none, none, none, some w2546, some w1769,
  none, none, none, none, none, none, none, none, none, some w2300, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17538, some w24811, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17603
]
private def group24_pathWords60 : PathTable 10 := ⟨#[
  0, 178365221425, 251665864225, 298089816865, 363621474865, 434991899425, 517984313905, 581519970865, 654820287265,
  728118944305, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 363621474835, 0, 517984313875,
  581519970835, 0, 728118944275, 0, 0, 0, 0, 369924675700, 0,
  517982987860, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  421236672325, 0, 591146411845, 654816918085, 0, 0, 0, 0, 0,
  0, 0, 517846836310, 0, 0, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 20024091185, 22675039009, 27186991665, 32374019617, 36344996641,
  40924176945, 45507434017, 0, 0, 15729116514, 18630613554, 22675038994, 27186993714, 0,
  36344996626, 40926267954, 0, 0, 0, 0, 20024091155, 23207776787, 27186991635,
  31764156947, 36947976723, 40924176915, 45507434019, 0, 0, 0, 0, 23122843764,
  26327292020, 32373941844, 36946650708, 40926057380, 43798525524, 0, 0, 0, 0,
  0, 26368116549, 32365427269, 36946732869, 41390597957, 43774478149, 0, 0, 0,
  0, 0, 0, 32365585494, 36810499158, 40924492070, 43798525014, 0, 0,
  0, 0, 0, 0, 0, 36946732359, 41390597447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391903864, 43774268536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43795171209, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2300656197, 2586994501, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2450760824
]⟩

private def group24_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451851921927, group24_pathWords60, 3, [4, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group24_pathWords60.checked 18451851921927 = true from checked_of_cells (cells := group24_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w1488, some w13272, some w1235, some w415, some w1262, some w2180, some w2559, some w2228, some w11, none, none,
  none, some w1234, none, some w1261, some w2179, none, some w2227, none, none, none, none, none,
  some w195, none, none, some w1956, none, some w0, none, none, none, none, some w30417, none,
  none, some w9448, none, some w67, none, none, none, none, none, some w1471, none, none,
  some w2366, none, none, none, none, none, none, none, some w1492, none, none, some w8749,
  none, none, none, none, none, none, none, some w1493, none, some w53, none, none,
  none, none, none, none, none, none, some w1530, none, none, none, none, none,
  none, none, none, none, none, some w13467, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w12826, some w3829, some w1976, some w27782,
  some w79, some w141, none, none, some w12766, some w2249, none, some w3828, some w1975, none, some w5037, some w142,
  none, none, none, some w134, some w1024, some w554, some w2808, some w4791, some w16, some w92, none, none,
  none, none, some w26481, some w9235, some w12907, some w15182, some w162, some w365, none, none, none, none,
  none, some w3529, some w2445, none, some w6505, some w4826, none, none, none, none, none, none,
  some w3533, some w2602, some w6158, some w192, none, none, none, none, none, none, none, some w4167,
  some w2345, some w29430, none, none, none, none, none, none, none, none, some w4376, some w2347,
  none, none, none, none, none, none, none, none, none, some w19139, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w23888, some w24017, none, none, some w2070, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w8405, none, none, some w25249, none, none, none, none,
  none, none, none, none, none, some w17823
]
private def group24_pathWords61 : PathTable 10 := ⟨#[
  0, 157463045425, 229370340385, 320385471265, 371390562865, 444690879265, 508226536225, 581519970865, 662589375265,
  728121033265, 0, 0, 0, 320385471250, 0, 444690879250, 508226536210, 0,
  662589375250, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  581519970835, 0, 728121033235, 0, 0, 0, 0, 371383675300, 0,
  0, 581518305700, 0, 728121028900, 0, 0, 0, 0, 0,
  444690866485, 0, 0, 662533539685, 0, 0, 0, 0, 0,
  0, 0, 517984097110, 0, 0, 705768364150, 0, 0, 0,
  0, 0, 0, 0, 591164159335, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662533527160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 705825354025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23211910177, 27190199073, 32374018849, 36344998177,
  40926265905, 45507564321, 0, 0, 14335646274, 20024091954, 0, 27190199058, 32374018834,
  0, 41411835954, 45507564306, 0, 0, 0, 18630611475, 23211910179, 27793179155,
  31764156947, 36344998179, 40926265875, 45507564579, 0, 0, 0, 0, 23211485604,
  27792642900, 31762491812, 36344900004, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793179189, 32374006069, 0, 41408497509, 44058249061, 0, 0, 0,
  0, 0, 0, 32374006614, 36947759958, 41408346230, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36947768679, 41408345447, 44066944359, 0,
  0, 0, 0, 0, 0, 0, 0, 41408484984, 44058236536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44114084649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1736660001, 1985186081,
  0, 0, 2843956257, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2022839126, 0, 0, 2754184022, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2753639783
]⟩

private def group24_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18176982139671, group24_pathWords61, 3, [0, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group24_pathWords61.checked 18176982139671 = true from checked_of_cells (cells := group24_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells62 : List (Option (WordWitness 10)) := [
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
  some w11067, some w149, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2141, none, none, some w11168, none, none, none,
  none, none, none, none, none, none, some w1386
]
private def group24_pathWords62 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 0, 0, 1420395297, 1737073441, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736643141, 0, 0, 2587390533, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2553357398
]⟩

private def group24_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451323240983, group24_pathWords62, 3, [0, 4, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group24_pathWords62.checked 18451323240983 = true from checked_of_cells (cells := group24_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w1774, some w3300, some w3, some w30422, some w2689, some w132, some w2561, some w152, some w4440, none, none,
  none, some w2, none, none, some w131, none, some w151, none, none, none, none, none,
  some w19413, some w2034, none, some w2045, none, some w3330, none, none, none, none, some w8008, none,
  none, some w97, none, some w135, none, none, none, none, none, some w8016, none, none,
  some w19748, none, none, none, none, none, none, none, some w8027, none, some w1513, none,
  none, none, none, none, none, none, none, some w5340, none, some w1679, none, none,
  none, none, none, none, none, none, some w1494, none, none, none, none, none,
  none, none, none, none, none, some w1562, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w2805, some w245, some w3660, some w290,
  some w6145, some w4830, none, none, some w6093, some w51, some w2884, some w258, some w708, some w292, some w1201, none,
  none, none, none, some w134, some w3145, some w26859, some w1742, some w4360, some w5025, some w19292, none, none,
  none, none, some w18197, some w11329, none, some w407, some w343, some w474, none, none, none, none,
  none, some w18313, some w9245, some w18557, some w2080, some w588, none, none, none, none, none, none,
  some w11343, some w15160, some w5571, some w3547, none, none, none, none, none, none, none, some w6134,
  some w5278, some w4823, none, none, none, none, none, none, none, none, some w2395, some w1794,
  none, none, none, none, none, none, none, none, none, some w2027, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1702, some w17375, none, none, some w12606, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w14547, none, none, some w11165, none, none, none,
  none, none, none, none, none, none, some w24526
]
private def group24_pathWords63 : PathTable 10 := ⟨#[
  0, 178365221425, 251662788385, 298089816865, 371385340465, 435043201585, 508224447265, 591167648305, 654820287265,
  728069730865, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  654820287250, 0, 0, 0, 0, 0, 371385340435, 435043201555, 0,
  591167648275, 0, 728069730835, 0, 0, 0, 0, 371281078660, 0,
  0, 591146415700, 0, 700391650900, 0, 0, 0, 0, 0,
  442939119685, 0, 0, 654079764325, 0, 0, 0, 0, 0,
  0, 0, 489956148310, 0, 662249636950, 0, 0, 0, 0,
  0, 0, 0, 0, 588967986535, 0, 700391638375, 0, 0,
  0, 0, 0, 0, 0, 0, 662249629000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700389414025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23211582241, 27188110113, 31764025905, 36344996641,
  40874963505, 45504358177, 0, 0, 15728924274, 18630613554, 23211582226, 27188110098, 31764027954,
  36344996626, 40926267954, 0, 0, 0, 0, 18630611475, 22726341139, 27787956755,
  31764025875, 36947978019, 40874963475, 45504358179, 0, 0, 0, 0, 23205226884,
  27683694980, 0, 36946736724, 41390601812, 43798525524, 0, 0, 0, 0,
  0, 27686246469, 30622259269, 35604473701, 41390602309, 43774478181, 0, 0, 0,
  0, 0, 0, 30663083094, 36273628246, 41391981654, 43774346326, 0, 0,
  0, 0, 0, 0, 0, 36813030759, 39212172647, 43798512999, 0,
  0, 0, 0, 0, 0, 0, 0, 41391973704, 43774338376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43796288649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1418306337, 1736745761, 0,
  0, 2554685217, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1730230853, 0, 0, 2586998853, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2450760790
]⟩

private def group24_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451868500487, group24_pathWords63, 3, [0, 4, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group24_pathWords63.checked 18451868500487 = true from checked_of_cells (cells := group24_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch72 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group24_seed0, group24_seed1, group24_seed2, group24_seed3, group24_seed4, group24_seed5, group24_seed6, group24_seed7, group24_seed8, group24_seed9, group24_seed10, group24_seed11, group24_seed12, group24_seed13, group24_seed14, group24_seed15, group24_seed16, group24_seed17, group24_seed18, group24_seed19, group24_seed20, group24_seed21, group24_seed22, group24_seed23, group24_seed24, group24_seed25, group24_seed26, group24_seed27, group24_seed28, group24_seed29, group24_seed30, group24_seed31, group24_seed32, group24_seed33, group24_seed34, group24_seed35, group24_seed36, group24_seed37, group24_seed38, group24_seed39, group24_seed40, group24_seed41, group24_seed42, group24_seed43, group24_seed44, group24_seed45, group24_seed46, group24_seed47, group24_seed48, group24_seed49, group24_seed50, group24_seed51, group24_seed52, group24_seed53, group24_seed54, group24_seed55, group24_seed56, group24_seed57, group24_seed58, group24_seed59, group24_seed60, group24_seed61, group24_seed62, group24_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end
