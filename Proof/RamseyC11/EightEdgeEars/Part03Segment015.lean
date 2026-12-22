module
import all RamseyC11.EightEdgeEars.Part01
import all RamseyC11.CliqueEarChecking

import all RamseyC11.EightEdgeEars.Part03Segment014


section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group29_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w24, some w1, some w3, some w78, some w120, none, none, some w423, some w13, none, none,
  none, some w2, none, some w119, none, none, none, some w12, none, none, none, some w25,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w414, some w274, some w14, some w302, some w1260, some w5828,
  some w80, some w973, none, none, some w17, some w273, some w15, some w303, some w1259, none, some w85, some w993,
  none, none, none, some w1052, some w111, some w1121, some w424, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, some w502, some w4367, none, none, none, none, none,
  none, some w87, some w21, none, none, none, none, none, none, none, none, none,
  some w96, some w23, some w1250, none, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4305,
  some w3806, some w149, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3510, some w7260, none, none, none, none,
  none, none, none, none, none, some w7783
]
private def group29_pathWords0 : PathTable 10 := ⟨#[
  0, 182946518065, 251665994785, 298089816865, 371390559265, 444690940705, 0, 0, 654820652065,
  728121033505, 0, 0, 0, 298089816850, 0, 444690940690, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 15729120289, 18648507169, 23211909921, 27238441761, 32374080289, 36345361441,
  40926266145, 45507494689, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 32374080274,
  0, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  32374080019, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 36345360676, 40925540644, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390589302, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1165531681, 1468637985, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1468637988, 1733964068, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073221
]⟩

private def group29_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19138510078519, group29_pathWords0, 3, [0, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group29_pathWords0.checked 19138510078519 = true from checked_of_cells (cells := group29_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w788, none, none, some w228, some w50, none, none, none, some w25,
  none, some w731, none, none, some w227, some w56, none, none, none, none, some w27, some w782,
  none, none, some w550, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w274, some w14, some w302, none, none,
  some w353, none, none, none, some w1477, some w273, some w15, some w303, some w1920, some w913, some w363, some w88,
  none, none, none, some w1052, some w111, some w1121, some w2169, some w881, some w1167, some w93, none, none,
  none, none, some w1582, some w82, some w895, some w997, some w9344, none, none, none, none, none,
  none, some w400, some w86, none, none, none, none, none, none, none, none, none,
  some w479, some w90, some w3166, none, none, none, none, none, none, none, none, some w1552,
  some w113, none, none, none, none, none, none, none, none, none, some w1745, some w114,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w9091, none, none, none,
  none, none, some w12619, none, none, none, none, none, none, none, none, none,
  some w11155
]
private def group29_pathWords1 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 0, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 444690940195, 0,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18648507169, 23211909921, 27238441761, 0, 0,
  40926290721, 0, 0, 0, 15729120274, 18648507154, 23211909906, 27238441746, 32374079794,
  36344959906, 40926290706, 45507564562, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  32374079779, 36344959651, 40926290451, 45507564563, 0, 0, 0, 0, 23498207764,
  27793175060, 32373940564, 36345360916, 40925540884, 0, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 41391572342, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983069970, 0, 0, 0,
  0, 0, 2557846290, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2557846035
]⟩

private def group29_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19138510078543, group29_pathWords1, 3, [1, 2, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group29_pathWords1.checked 19138510078543 = true from checked_of_cells (cells := group29_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w120, none, none, some w110, some w13, none, none,
  none, some w2, none, some w119, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w1162,
  none, none, some w428, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1245, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w1899, some w274, some w14, some w1601, some w1260, some w526,
  some w80, some w973, none, none, some w183, some w273, some w15, some w1600, some w1259, none, some w85, some w993,
  none, none, none, some w1052, some w111, some w1121, none, none, some w1167, none, none, none,
  none, none, some w1599, some w168, some w1322, some w1584, some w8575, none, none, none, none, none,
  none, some w752, some w169, none, none, none, none, none, none, none, none, none,
  some w862, some w174, some w2762, none, none, none, none, none, none, none, none, some w1521,
  some w167, none, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1822, none, none,
  none, none, none, none, none, none, none, none, none, some w14456, none, some w4305,
  none, some w149, none, none, none, none, none, none, none, some w2242, none, some w312,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9986
]
private def group29_pathWords2 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690940705, 0, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 444690940690, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 0, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 14050433569, 18648507169, 23211909921, 27793183521, 32374080289, 36344969761,
  40926266145, 45507494689, 0, 0, 14049315234, 18648507154, 23211909906, 27793183506, 32374080274,
  0, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  0, 0, 40926290451, 0, 0, 0, 0, 0, 23498203444,
  27793170740, 32373871444, 36345356596, 40925536564, 0, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 41373877622, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714634545, 0, 1165531681, 0, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 1165531698, 0, 1737073426,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1733959988
]⟩

private def group29_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19138510078759, group29_pathWords2, 3, [0, 1, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group29_pathWords2.checked 19138510078759 = true from checked_of_cells (cells := group29_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, none, some w107, some w614, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w3184,
  none, some w3087, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w3314, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w3967, some w3820, some w2248, some w14, some w2388, some w1466, some w2446,
  some w353, some w41, none, none, some w17, some w2247, some w15, some w2495, none, some w2543, some w363, none,
  none, none, none, some w158, some w111, some w1321, some w424, some w2149, some w16, some w92, none, none,
  none, none, some w3827, some w22, none, some w502, some w4006, none, none, none, none, none,
  none, some w87, some w21, some w1218, none, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w3671,
  some w35, none, none, none, none, none, none, none, none, none, some w4005, some w37,
  none, none, none, none, none, none, none, none, none, some w4622, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2140,
  none, none, none, some w2659, some w6417, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3808, some w14724, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24889
]
private def group29_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 0, 591152960545, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 444690940435, 0,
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
  36949095186, 40926290706, 0, 0, 0, 0, 18630613539, 23211909651, 27793183779,
  32374080019, 36945811059, 40926265875, 45507564579, 0, 0, 0, 0, 24319045924,
  27793174820, 0, 36345360676, 41429709092, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36945606501, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36948943159, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41427276664, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44361136009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164392993, 0, 0, 0,
  2271585057, 2589356833, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271585060, 2589356836, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2589205368
]⟩

private def group29_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19138509685271, group29_pathWords3, 3, [0, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group29_pathWords3.checked 19138509685271 = true from checked_of_cells (cells := group29_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, none, some w120, none, some w809, none, some w13, none, none,
  none, none, none, some w119, none, some w808, none, some w12, none, none, none, some w25,
  none, some w322, none, none, none, none, none, none, none, none, some w77, some w1162,
  none, none, some w428, none, none, none, none, none, none, some w66, none, some w967,
  none, none, none, none, none, none, none, none, some w74, some w8705, some w6212, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w1899, some w209, some w12845, some w2251, some w1260, some w28172,
  some w80, some w973, none, none, some w183, none, some w12844, some w4779, some w1259, some w28171, some w85, some w993,
  none, none, none, some w1052, some w1120, some w1121, none, none, some w11483, none, none, none,
  none, none, some w1599, some w168, none, some w1584, some w8575, none, none, none, none, none,
  none, some w308, some w169, some w3282, some w2299, none, none, none, none, none, none, none,
  some w336, some w174, some w18922, none, none, none, none, none, none, none, none, some w1521,
  some w167, none, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1822, none, none,
  none, none, none, none, none, none, none, none, none, some w17204, none, none,
  none, some w9110, none, some w250, none, none, none, none, none, none, none, some w23825,
  none, some w1021, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3957
]
private def group29_pathWords4 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 444690940705, 0, 591185527585, 0,
  728121033505, 0, 0, 0, 0, 0, 444690940690, 0, 591185527570,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 0, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 591129692005, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691990, 654784408150, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 14050433569, 18630613537, 24319050529, 27186993697, 32374080289, 36949148449,
  40926266145, 45507494689, 0, 0, 14049315234, 0, 24319050514, 27793183794, 32374080274,
  36949148434, 40926266130, 45507494674, 0, 0, 0, 18648506899, 22675038739, 27238441491,
  0, 0, 40924193299, 0, 0, 0, 0, 0, 23498203444,
  27793170740, 0, 36345356596, 40925536564, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945741669, 41373878117, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373878102, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 710308913, 0, 0, 0, 1702402593, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 1699187106,
  0, 2271560466, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309108822
]⟩

private def group29_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18863632433703, group29_pathWords4, 3, [0, 1, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group29_pathWords4.checked 18863632433703 = true from checked_of_cells (cells := group29_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w788, some w1111, none, some w228, some w50, none, none, none, some w25,
  none, some w731, some w1556, none, some w227, some w56, none, none, none, none, some w27, some w344,
  none, none, some w550, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, none,
  some w353, none, none, none, some w436, some w11260, some w15, some w1343, some w1920, some w913, some w363, some w88,
  none, none, none, some w14901, some w111, some w1354, some w2169, some w881, some w1167, some w93, none, none,
  none, none, some w563, some w82, some w895, some w997, some w3066, some w1009, none, none, none, none,
  none, some w400, some w86, none, some w1057, none, none, none, none, none, none, none,
  some w479, some w90, none, none, none, none, none, none, none, none, none, some w662,
  some w113, none, none, none, none, none, none, none, none, none, some w711, some w114,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3950, none, none, none, none,
  some w611, none, none, none, none, none, none, none, none, none, some w12633
]
private def group29_pathWords5 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 508217039410, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 444690940195, 508217039395,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 0,
  40926290721, 0, 0, 0, 15729124626, 17590278706, 23211909906, 27793183762, 32374079794,
  36344959906, 40926290706, 45507564562, 0, 0, 0, 17590278691, 23211909651, 27793183763,
  32374079779, 36344959651, 40926290451, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373940564, 36345360916, 40926290452, 43790136916, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 0, 41391589221, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164411171, 0,
  0, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2589358100
]⟩

private def group29_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19138511651407, group29_pathWords5, 3, [2, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group29_pathWords5.checked 19138511651407 = true from checked_of_cells (cells := group29_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, some w730, some w788, some w1111, none, some w8059, some w50, none, none, none, some w25,
  some w1589, some w731, some w1556, none, some w13408, some w56, none, none, none, none, some w27, none,
  some w401, none, some w550, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, none,
  some w353, none, none, none, none, some w7310, some w15, some w1343, some w1920, some w11406, some w363, some w88,
  none, none, none, some w7851, some w111, some w1354, some w2169, some w18607, some w1167, some w93, none, none,
  none, none, some w563, some w82, some w2890, some w997, some w3066, some w1009, none, none, none, none,
  none, some w675, some w86, none, some w1057, none, none, none, none, none, none, none,
  some w725, some w90, none, none, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3950, none, none, none, none,
  some w611, none, none, none, none, none, none, none, none, none, some w12633
]
private def group29_pathWords6 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 444690940210, 508217039410, 0,
  654816074290, 728121033010, 0, 0, 0, 298089816595, 361154255395, 444690940195, 508217039395,
  0, 654816074275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 0,
  40926290721, 0, 0, 0, 0, 18699810322, 23211909906, 27793183762, 32374079794,
  36340783666, 40926290706, 45507564562, 0, 0, 0, 18699810323, 23211909651, 27793183763,
  32374079779, 36340783651, 40926290451, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373872212, 36345360916, 40926290452, 43790136916, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 0, 41391589221, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164411171, 0,
  0, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2589358100
]⟩

private def group29_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19138511652367, group29_pathWords6, 3, [2, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group29_pathWords6.checked 19138511652367 = true from checked_of_cells (cells := group29_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w788, some w1111, none, some w228, some w50, none, none, none, some w25,
  none, some w731, some w1556, none, some w227, some w56, none, none, none, none, some w27, none,
  none, some w311, some w550, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, none,
  some w353, none, none, none, none, some w8475, some w15, some w1343, some w1920, some w9328, some w363, some w88,
  none, none, none, some w8474, some w111, some w1354, some w2169, some w11454, some w1167, some w93, none, none,
  none, none, some w563, some w82, none, some w997, some w3066, some w1009, none, none, none, none,
  none, some w675, some w86, some w958, some w1057, none, none, none, none, none, none, none,
  some w725, some w90, some w10269, none, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9097, none, none, none, none,
  some w611, none, none, none, none, none, none, none, none, none, some w12633
]
private def group29_pathWords7 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 508217039410, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 444690940195, 508217039395,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 0,
  40926290721, 0, 0, 0, 0, 18699809074, 23211909906, 27793183762, 32374079794,
  36949094706, 40926290706, 45507564562, 0, 0, 0, 18699809059, 23211909651, 27793183763,
  32374079779, 36949094691, 40926290451, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 36345360916, 40926290452, 43790136916, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36946712421, 41391589221, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 40920885846, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1168738067, 0,
  0, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2589358100
]⟩

private def group29_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19138511684111, group29_pathWords7, 3, [2, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group29_pathWords7.checked 19138511684111 = true from checked_of_cells (cells := group29_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w788, some w1111, none, some w228, some w50, none, none, none, some w25,
  none, some w731, some w1556, none, some w227, some w56, none, none, none, none, some w27, some w782,
  none, none, some w550, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w274, some w14, some w302, none, none,
  some w353, none, none, none, some w1477, some w273, some w15, some w303, some w1920, some w913, some w363, some w88,
  none, none, none, some w1052, some w111, some w1121, some w2169, some w881, some w1167, some w93, none, none,
  none, none, some w1582, some w82, none, some w997, some w9344, some w1009, none, none, none, none,
  none, some w675, some w86, none, some w1057, none, none, none, none, none, none, none,
  some w725, some w90, some w10293, none, none, none, none, none, none, none, none, some w1552,
  some w113, none, none, none, none, none, none, none, none, none, some w1745, some w114,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3950, none, none, none, none,
  some w11155, none, none, none, none, none, none, none, none, none, some w12618
]
private def group29_pathWords8 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 508217039410, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 444690940195, 508217039395,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18648507169, 23211909921, 27238441761, 0, 0,
  40926290721, 0, 0, 0, 15729120274, 18648507154, 23211909906, 27238441746, 32374079794,
  36344959906, 40926290706, 45507564562, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  32374079779, 36344959651, 40926290451, 45507564563, 0, 0, 0, 0, 23498207764,
  27793175060, 0, 36345360916, 40925540884, 43790136916, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 0, 41391589221, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 41391589206, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164411171, 0,
  0, 0, 0, 2557846035, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557846036
]⟩

private def group29_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19138512175631, group29_pathWords8, 3, [2, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group29_pathWords8.checked 19138512175631 = true from checked_of_cells (cells := group29_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w120, some w853, none, some w110, some w13, none, none,
  none, some w2, none, some w119, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  none, none, some w428, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w1318, some w14, some w1601, some w1260, some w526,
  some w80, some w141, none, none, some w183, some w51, some w15, some w1600, some w1259, none, some w85, some w142,
  none, none, none, some w158, some w111, none, none, none, some w1167, none, none, none,
  none, none, some w264, some w168, some w1322, some w1584, some w2603, some w1130, none, none, none, none,
  none, some w752, some w169, none, some w1160, none, none, none, none, none, none, none,
  some w862, some w174, none, none, none, none, none, none, none, none, none, some w1053,
  some w167, none, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, some w17205, none, some w295,
  none, some w6844, none, none, none, none, none, none, none, some w1498, none, some w12519,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1841
]
private def group29_pathWords9 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690940705, 508219136545, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 444690940690, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  0, 0, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630588961, 23211909921, 27793183521, 32374080289, 36344969761,
  40926266145, 45507564321, 0, 0, 14049315234, 18630613554, 23211909906, 27793183506, 32374080274,
  0, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 40926290451, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373871444, 36345356596, 40926290484, 43507021396, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 0, 41373894501, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 710309937, 0, 1164411681, 0, 1705607969, 0,
  0, 0, 0, 0, 0, 0, 1164411666, 0, 1705607954,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073204
]⟩

private def group29_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19138517943079, group29_pathWords9, 3, [0, 1, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group29_pathWords9.checked 19138517943079 = true from checked_of_cells (cells := group29_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w120, some w853, none, some w110, some w13, none, none,
  none, some w2, none, some w119, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w1162,
  none, none, some w428, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1245, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w1899, some w274, some w14, some w18331, some w1260, some w526,
  some w80, some w973, none, none, some w183, some w273, some w15, some w18330, some w1259, none, some w85, some w993,
  none, none, none, some w1052, some w111, some w1121, none, none, some w1167, none, none, none,
  none, none, some w1599, some w168, none, some w1584, some w8575, some w1130, none, none, none, none,
  none, some w308, some w169, none, some w1160, none, none, none, none, none, none, none,
  some w336, some w174, some w7950, none, none, none, none, none, none, none, none, some w1521,
  some w167, none, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1822, none, none,
  none, none, none, none, none, none, none, none, none, some w17205, none, some w295,
  none, some w6844, none, none, none, none, none, none, none, some w1498, none, some w12519,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9986
]
private def group29_pathWords10 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690940705, 508219136545, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 444690940690, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 0, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 14050433569, 18648507169, 23211909921, 27743847201, 32374080289, 36344969761,
  40926266145, 45507494689, 0, 0, 14049315234, 18648507154, 23211909906, 27743847186, 32374080274,
  0, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  0, 0, 40926290451, 0, 0, 0, 0, 0, 23498203444,
  27793170740, 0, 36345356596, 40925536564, 43507021396, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 41373894501, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373894486, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 710309937, 0, 1164411681, 0, 1705607969, 0,
  0, 0, 0, 0, 0, 0, 1164411666, 0, 1705607954,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1733959988
]⟩

private def group29_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19138518467111, group29_pathWords10, 3, [0, 1, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group29_pathWords10.checked 19138518467111 = true from checked_of_cells (cells := group29_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w120, some w8687, none, some w8736, some w13, none, none,
  some w26, some w2, some w824, some w119, some w8686, none, some w8735, some w12, none, none, none, none,
  none, some w731, some w8685, none, some w8077, some w56, none, none, none, none, some w27, none,
  none, none, some w550, none, none, none, none, none, none, some w31, none, none,
  some w650, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w9471, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w11241, some w130, some w5522, some w14, some w8491, some w1260, none,
  some w80, some w7983, none, none, some w7305, some w5800, some w15, some w8490, some w1259, some w15184, some w85, some w7982,
  none, none, none, none, none, some w1354, some w9256, none, some w11536, some w93, none, none,
  none, none, some w201, some w82, none, some w997, some w3286, none, none, none, none, none,
  none, some w239, some w86, none, some w4814, some w1542, none, none, none, none, none, none,
  some w232, some w90, some w13092, none, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w7802, some w12684, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group29_pathWords11 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690940705, 508326069025, 0, 662875685665,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 444690940690, 508326069010, 0,
  662875685650, 728121033490, 0, 0, 0, 0, 0, 444690940195, 508326068515,
  0, 662875685155, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 653927884135, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9568680001, 15729124673, 19451454241, 23211909921, 27289731873, 32374080289, 0,
  40926266145, 44400395041, 0, 0, 15659926546, 19451454226, 23211909906, 27289731858, 32374080274,
  36345361426, 40926266130, 44400395026, 0, 0, 0, 0, 0, 27793183763,
  31770379283, 0, 41429730323, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36345360916, 40926290708, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 41390737253, 43789879141, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40870492758, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2554700562, 2775024658, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group29_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001087377967, group29_pathWords11, 3, [1, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group29_pathWords11.checked 19001087377967 = true from checked_of_cells (cells := group29_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w19408, some w120, some w8687, some w809, some w8736, some w13, none, none,
  none, none, none, some w119, some w8686, some w808, some w8735, some w12, none, none, none, some w25,
  some w6538, some w322, some w921, none, some w31858, none, none, none, none, none, some w77, none,
  none, none, some w428, none, none, none, none, none, none, some w66, none, some w967,
  some w1910, none, none, none, none, none, none, none, some w74, none, some w6212, none,
  none, none, none, none, none, none, none, some w81, some w11731, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w10108, none, none, none, none, none, none,
  some w80, some w7983, none, none, none, none, none, none, none, none, some w85, some w7982,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, some w17204, none, none,
  none, none, none, none, some w24714, some w25305, none, none, none, none, none, none,
  none, none, some w3810, some w25304, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w9154
]
private def group29_pathWords12 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 371322364465, 444690940705, 508326069025, 591185527585, 662875685665,
  728121033505, 0, 0, 0, 0, 0, 444690940690, 508326069010, 591185527570,
  662875685650, 728121033490, 0, 0, 0, 298089816595, 371322364435, 434991899155, 508224446995,
  0, 654032871955, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 591129692005, 661982054245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654784408150, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 653960324455, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11364959281, 0, 0, 0, 0, 0, 0,
  40926266145, 44400395041, 0, 0, 0, 0, 0, 0, 0,
  0, 40926266130, 44400395026, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 710308913, 0, 0, 0, 0, 0,
  0, 2557762081, 2775008033, 0, 0, 0, 0, 0, 0,
  0, 0, 2557891634, 2775008018, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719172489
]⟩

private def group29_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18863648686631, group29_pathWords12, 2, [0, 1, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group29_pathWords12.checked 18863648686631 = true from checked_of_cells (cells := group29_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w132, none, none, none, none, none,
  some w26, some w2, none, some w788, some w131, none, some w9487, some w50, none, none, none, none,
  none, some w731, some w8685, none, some w8077, some w56, none, none, none, none, some w27, none,
  none, none, some w550, none, none, none, none, none, none, some w31, none, none,
  some w650, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w5359, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w11241, some w130, some w5522, some w14, some w4776, some w1344, none,
  some w353, none, none, none, some w7305, some w5800, some w15, some w5809, some w10177, none, some w363, some w88,
  none, none, none, none, none, some w1354, some w9256, none, some w11536, some w93, none, none,
  none, none, some w201, some w82, some w27232, some w997, some w3286, some w1009, none, none, none, none,
  none, some w239, some w86, none, some w1057, some w1542, none, none, none, none, none, none,
  some w232, some w90, some w5283, none, none, none, none, none, none, none, none, some w268,
  some w113, some w8604, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w9998, none, some w7802, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2871
]
private def group29_pathWords13 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 508224447265, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 508224447250, 0,
  662875685170, 728121033010, 0, 0, 0, 0, 0, 444690940195, 508326068515,
  0, 662875685155, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265415015, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9568680001, 15729124673, 19451454241, 23211909921, 27787633441, 31764027953, 0,
  40926290721, 0, 0, 0, 15659926546, 19451454226, 23211909906, 27787633426, 31770379282,
  0, 40926290706, 45507564562, 0, 0, 0, 0, 0, 27793183763,
  31770379283, 0, 41429730323, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 31769960836, 36345360916, 40926290708, 43790136916, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 41391589221, 43789879141, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41391588438, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43790124391, 0,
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

private def group29_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001089475087, group29_pathWords13, 3, [1, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group29_pathWords13.checked 19001089475087 = true from checked_of_cells (cells := group29_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, none, some w120, some w8687, none, some w8736, some w13, none, none,
  none, none, none, some w119, some w8686, none, some w8735, some w12, none, none, none, some w25,
  none, none, some w921, none, none, none, none, none, none, none, some w77, none,
  none, none, some w428, none, none, none, none, none, none, some w66, none, none,
  some w1910, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w4861, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w10108, some w11251, some w14907, some w1282, some w8491, some w1260, none,
  some w80, some w7983, none, none, some w183, none, none, some w8490, some w1259, none, some w85, some w7982,
  none, none, none, some w10121, some w111, some w10152, some w2020, none, some w1167, none, none, none,
  none, none, some w264, some w168, some w27229, some w1584, some w2603, some w1130, none, none, none, none,
  none, some w308, some w169, none, some w1160, some w2451, none, none, none, none, none, none,
  some w336, some w174, some w6151, none, none, none, none, none, none, none, none, some w385,
  some w167, some w7963, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w2737, none, some w17721, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2434
]
private def group29_pathWords14 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 444690940705, 508326069025, 0, 662875685665,
  728121033505, 0, 0, 0, 0, 0, 444690940690, 508326069010, 0,
  662875685650, 728121033490, 0, 0, 0, 298089816595, 0, 0, 508224446995,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 661982054245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982299495, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11364959281, 14100617761, 18127149601, 23211909681, 27289731873, 32374080289, 0,
  40926266145, 44400395041, 0, 0, 14049315234, 0, 0, 27289731858, 32374080274,
  0, 40926266130, 44400395026, 0, 0, 0, 19451453971, 23211909651, 27787633171,
  31764027939, 0, 40926290451, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 31769891716, 36345356596, 40926290484, 43507021396, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 41373894501, 43506763621, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373893718, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43507008871, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985250081,
  0, 2589229857, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586002791
]⟩

private def group29_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18863656813095, group29_pathWords14, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group29_pathWords14.checked 18863656813095 = true from checked_of_cells (cells := group29_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w120, none, none, some w110, some w13, none, none,
  none, some w2, none, some w119, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  some w633, none, some w428, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w812, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w209, some w14, some w1601, some w1260, some w526,
  some w80, some w141, none, none, some w183, some w51, some w15, some w1600, some w1259, none, some w85, some w142,
  none, none, none, some w158, some w111, none, some w1158, none, some w1167, none, none, none,
  none, none, some w264, some w10154, some w2256, some w1584, some w2603, none, none, none, none, none,
  none, some w752, some w169, none, none, none, none, none, none, none, none, none,
  some w862, some w174, some w7399, some w1793, none, none, none, none, none, none, none, some w1053,
  some w167, none, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, some w1895, none, none, some w772, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17377, none, none, some w12610, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1670
]
private def group29_pathWords15 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690940705, 0, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 444690940690, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  508292636980, 0, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630613537, 23211909921, 27793183521, 32374080289, 36344969761,
  40926266145, 45507564321, 0, 0, 14049315234, 18630613554, 23211909906, 27793183506, 32374080274,
  0, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 0,
  31768289811, 0, 40926290451, 0, 0, 0, 0, 0, 23211909684,
  27788976436, 31768289844, 36345356596, 40926290484, 0, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 41373882486, 43506751606, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 1736786721, 0,
  0, 2557891361, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1736811060, 0, 0, 2556043572, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2585867350
]⟩

private def group29_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19138543108903, group29_pathWords15, 3, [0, 3, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group29_pathWords15.checked 19138543108903 = true from checked_of_cells (cells := group29_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w120, none, none, some w110, some w13, none, none,
  none, some w2, none, some w119, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w6545,
  some w633, some w426, some w428, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w812, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w6883, some w7843, some w2248, some w14, some w2388, some w1260, some w2446,
  some w80, some w2153, none, none, some w183, some w2247, some w15, some w2495, some w1259, some w2543, some w85, some w2173,
  none, none, none, some w158, some w111, none, some w1158, none, some w1167, none, none, none,
  none, none, some w264, some w10154, some w2256, some w1584, some w2603, none, none, none, none, none,
  none, some w308, some w169, some w1218, none, none, none, none, none, none, none, none,
  some w336, some w174, some w7949, some w1793, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w6943, some w161,
  none, none, none, none, none, none, none, none, none, some w6952, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, some w1895, none, none, some w5497, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17377, none, none, some w12610, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1670
]
private def group29_pathWords16 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690940705, 0, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 444690940690, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 443206506580,
  508292636980, 591129704020, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434026801, 14870420001, 18699809569, 23211909921, 27289744161, 32374080289, 36949095201,
  40926266145, 45505475361, 0, 0, 14049315234, 18699809554, 23211909906, 27289744146, 32374080274,
  36949095186, 40926266130, 45505475346, 0, 0, 0, 18630613539, 23211909651, 0,
  31768289811, 0, 40926290451, 0, 0, 0, 0, 0, 23211909684,
  27788976436, 31768289844, 36345356596, 40926290484, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945606501, 0, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373890646, 43506751606, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373890136, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506951561, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 1736786721, 0,
  0, 2555802401, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1736811060, 0, 0, 2556043572, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2585867350
]⟩

private def group29_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19138543239719, group29_pathWords16, 3, [0, 3, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group29_pathWords16.checked 19138543239719 = true from checked_of_cells (cells := group29_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w120, none, none, some w110, some w13, none, none,
  none, some w2, none, some w119, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w6546,
  some w633, none, some w428, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1245, some w812, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w1899, some w274, some w14, some w1971, some w1260, some w526,
  some w80, some w973, none, none, some w183, some w273, some w15, some w2168, some w1259, none, some w85, some w993,
  none, none, none, some w1052, some w111, some w7327, some w1158, none, some w1167, none, none, none,
  none, none, some w1599, some w10154, some w8503, some w1584, some w8575, none, none, none, none, none,
  none, some w308, some w169, none, none, none, none, none, none, none, none, none,
  some w336, some w174, some w2762, some w1793, none, none, none, none, none, none, none, some w1521,
  some w167, none, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1822, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, some w1895, none, none, some w2738, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9986, none, none, some w12610, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1670
]
private def group29_pathWords17 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690940705, 0, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 444690940690, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 443868127540,
  508292636980, 0, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 661982042230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 14050433569, 18648507169, 23211909921, 27741758241, 32374080289, 36344969761,
  40926266145, 45507494689, 0, 0, 14049315234, 18648507154, 23211909906, 27741758226, 32374080274,
  0, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27741757971,
  31768289811, 0, 40926290451, 0, 0, 0, 0, 0, 23498203444,
  27788976436, 31551267124, 36345356596, 40925536564, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373877622, 43506751606, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 1736786721, 0,
  0, 2557821729, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1733959988, 0, 0, 2556043572, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2585867350
]⟩

private def group29_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19138543632935, group29_pathWords17, 3, [0, 3, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group29_pathWords17.checked 19138543632935 = true from checked_of_cells (cells := group29_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w788, some w1111, none, some w228, some w50, none, none, none, some w25,
  none, some w731, some w1556, none, some w227, some w56, none, none, none, none, some w27, none,
  some w699, none, some w550, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, some w275, none,
  some w353, none, none, none, none, some w11260, some w15, some w1343, some w289, some w913, some w363, some w88,
  none, none, none, some w14901, some w111, some w1354, some w1158, some w881, some w1167, some w93, none, none,
  none, none, some w563, some w9234, some w3662, some w997, some w3066, some w1009, none, none, none, none,
  none, some w675, some w86, none, some w1057, none, none, none, none, none, none, none,
  some w725, some w90, some w4811, some w2081, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17376, none, none,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165
]
private def group29_pathWords18 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 508217039410, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 444690940195, 508217039395,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 31768290081, 0,
  40926290721, 0, 0, 0, 0, 17590278706, 23211909906, 27793183762, 31768290066,
  36344959906, 40926290706, 45507564562, 0, 0, 0, 17590278691, 23211909651, 27793183763,
  31768289811, 36344959651, 40926290451, 45507564563, 0, 0, 0, 0, 23211909652,
  27788980756, 31768289812, 36345360916, 40926290452, 43790136916, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 0, 41391589221, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 41373948022, 43789867126, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1736811027, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270
]⟩

private def group29_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19138545205775, group29_pathWords18, 3, [2, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group29_pathWords18.checked 19138545205775 = true from checked_of_cells (cells := group29_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w788, some w7458, none, some w228, some w50, none, none, none, some w25,
  none, some w731, some w8031, none, some w227, some w56, none, none, none, none, some w27, some w344,
  some w8030, none, some w550, none, none, none, none, none, none, some w31, some w944, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1570, some w349, none, none, some w9258, none, some w363, none,
  none, none, none, some w1431, none, none, some w9259, none, some w1167, none, none, none,
  none, none, none, none, some w7351, none, some w7939, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w113, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w9961, some w6044, none, none,
  some w12548, none, some w11152, none, none, none, none, some w12472, none, none, some w14594, none,
  some w12611, none, none, none, none, none, none, none, some w9122, none, some w17659, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w6071
]
private def group29_pathWords19 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 509115449650, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 444690940195, 509115449635,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  509115310420, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15729054738, 18631729938, 0, 0, 31819715602,
  0, 40926290706, 0, 0, 0, 0, 18631729683, 0, 0,
  31819715603, 0, 40926290451, 0, 0, 0, 0, 0, 0,
  0, 32318829076, 0, 40908763668, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983065874, 1164483122, 0, 0,
  2019926802, 0, 2556797714, 0, 0, 0, 0, 1164483107, 0,
  0, 2019926547, 0, 2556797459, 0, 0, 0, 0, 0,
  0, 0, 1985622548, 0, 2556797460, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586973543
]⟩

private def group29_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19138576663119, group29_pathWords19, 2, [1, 2, 3, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group29_pathWords19.checked 19138576663119 = true from checked_of_cells (cells := group29_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w120, some w9439, none, some w110, some w13, none, none,
  none, some w2, none, some w119, some w9438, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  some w6553, none, some w428, none, none, none, none, none, none, some w66, some w1557, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1716, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1844, none, some w342, none, some w8501, some w1260, none,
  none, none, none, none, none, some w349, none, some w8500, some w1259, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w168, some w9267, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w862, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17209, none, some w9095,
  none, some w23933, some w1499, none, none, none, none, none, none, some w6044, none, some w23932,
  some w6054, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w11096, some w11104, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w7787
]
private def group29_pathWords20 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690940705, 509115450145, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 444690940690, 509115450130, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  509115241300, 0, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 509115241285, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982041735, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434087473, 0, 18631729953, 0, 28079112993, 32374080289, 0,
  0, 0, 0, 0, 0, 18631729938, 0, 28079112978, 32374080274,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793170740, 32318824756, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714630449, 0, 1164483105, 0, 1754944289, 2019902241,
  0, 0, 0, 0, 0, 0, 1164483122, 0, 1754944274,
  2019902226, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1754931508, 1985618228, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023367510
]⟩

private def group29_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19138576663335, group29_pathWords20, 2, [0, 1, 3, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group29_pathWords20.checked 19138576663335 = true from checked_of_cells (cells := group29_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, some w730, some w788, some w7458, none, some w8059, some w50, none, none, none, some w9414,
  none, some w731, some w8031, none, none, some w56, none, none, none, none, some w27, none,
  some w401, none, some w550, none, none, none, none, none, none, some w31, some w944, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2965, some w130, some w342, some w14, none, none, none,
  some w353, none, none, none, some w1570, some w349, some w15, some w1343, some w9258, some w11406, some w363, some w88,
  none, none, none, some w7851, some w14989, some w1354, some w9259, none, some w123, some w93, none, none,
  none, none, some w1687, some w82, some w7351, some w997, some w7939, none, none, none, none, none,
  none, some w1816, some w86, none, some w18889, none, none, none, none, none, none, none,
  some w232, some w90, none, none, none, none, none, none, none, none, none, some w268,
  some w113, some w2452, none, none, none, none, none, none, none, none, some w1576, some w114,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23565, none, none,
  some w12548, none, some w11152, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w9122, none, some w24700, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2871
]
private def group29_pathWords21 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 444690940210, 509115449650, 0,
  654816074290, 728121033010, 0, 0, 0, 299196965155, 0, 444690940195, 509115449635,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573000513, 15729124673, 18631729953, 23211909921, 0, 0, 0,
  40926290721, 0, 0, 0, 15729054738, 18631729938, 23211909906, 27793183762, 31819715602,
  36340783666, 40926290706, 45507564562, 0, 0, 0, 18699810323, 24319058211, 27793183763,
  31819715603, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23229772308,
  27793175060, 32318829076, 36345360916, 40908763668, 0, 0, 0, 0, 0,
  0, 28078973253, 32373940549, 0, 40925995941, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43789866631, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1168737810, 0, 0,
  2019926802, 0, 2556797714, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1985622548, 0, 2556797716, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586920295
]⟩

private def group29_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001137710607, group29_pathWords21, 3, [1, 3, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group29_pathWords21.checked 19001137710607 = true from checked_of_cells (cells := group29_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w241, some w704, some w120, some w9439, none, some w13409, some w13, none, none,
  none, some w240, none, some w119, some w9438, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w265, none, some w428, none, none, none, none, none, none, some w66, some w1557, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1716, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1844, some w2116, some w18122, some w2492, some w8501, some w1260, some w15177,
  some w80, some w1334, none, none, some w183, some w18121, some w2491, some w8500, some w1259, none, some w85, some w1358,
  none, none, none, some w1431, some w111, none, none, none, some w1167, none, none, none,
  none, none, some w1968, some w168, some w9267, some w1584, some w10267, none, none, none, none, none,
  none, some w2332, some w169, none, some w13109, none, none, none, none, none, none, none,
  some w336, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, some w2548, none, none, none, none, none, none, none, none, some w1904, some w161,
  none, none, none, none, none, none, none, none, none, some w1998, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w17242,
  none, none, some w1499, none, some w2430, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w11104, none, some w17660, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2434
]
private def group29_pathWords22 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 299196965665, 361691126305, 444690940705, 509115450145, 0, 654818171425,
  728121033505, 0, 0, 0, 299196965650, 0, 444690940690, 509115450130, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 0, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 509115241285, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982041735, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434087473, 14049384993, 18699805473, 24319058721, 28079112993, 32374080289, 36342880801,
  40926266145, 45506446113, 0, 0, 14049315234, 18699805458, 24319058706, 28079112978, 32374080274,
  0, 40926266130, 45506446098, 0, 0, 0, 18631729683, 23211909651, 0,
  0, 0, 40926290451, 0, 0, 0, 0, 0, 23229767988,
  27793170740, 32318824756, 36345356596, 40908759348, 0, 0, 0, 0, 0,
  0, 28078904133, 32373871429, 0, 40926122661, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43506751111, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877608, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751113, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1130928673, 0, 0, 2019902241,
  0, 2556773153, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1985618228, 0, 2556797492, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586002791
]⟩

private def group29_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18863698760231, group29_pathWords22, 3, [0, 3, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group29_pathWords22.checked 18863698760231 = true from checked_of_cells (cells := group29_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w2131, none, none, none, none, none, none, none, none,
  some w26, some w2130, none, some w788, some w7458, none, some w228, some w50, none, none, none, some w10379,
  none, some w731, some w8031, none, some w227, some w56, none, none, none, none, some w6979, some w782,
  some w6988, none, some w550, none, none, none, none, none, none, some w31, some w944, none,
  none, none, none, none, none, none, none, none, some w34, some w906, some w8072, none,
  none, none, none, none, none, none, none, some w39, some w1102, none, none, none,
  none, none, none, none, none, none, some w7008, none, none, none, none, none,
  none, none, none, none, none, some w7013, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w342, some w3973, some w302, some w3977, none,
  some w353, none, none, none, some w1570, some w349, some w4143, some w303, some w5002, some w913, some w363, some w88,
  none, none, none, some w1431, some w11306, some w1121, some w11348, some w881, some w1167, some w93, none, none,
  none, none, some w1687, some w26955, some w7351, some w997, some w7939, none, none, none, none, none,
  none, some w1816, some w86, none, none, none, none, none, none, none, none, none,
  some w725, some w90, some w3166, some w11568, none, none, none, none, none, none, none, some w1552,
  some w113, some w2452, none, none, none, none, none, none, none, none, some w1576, some w10322,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14594, none,
  some w12611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w9151
]
private def group29_pathWords23 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298341475105, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298341475090, 0, 444690940210, 509115449650, 0,
  654820250530, 728121033010, 0, 0, 0, 298341474835, 0, 444690940195, 509115449635,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 375417090580, 435815068180,
  504266109460, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 662265157510, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157480, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637869705,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18631729953, 23463568161, 27238441761, 31516631841, 0,
  40926290721, 0, 0, 0, 15729054738, 18631729938, 23463568146, 27238441746, 31516631826,
  36344959906, 40926290706, 45507564562, 0, 0, 0, 18631729683, 23463567891, 27238441491,
  31516631571, 36344959651, 40926290451, 45507564563, 0, 0, 0, 0, 23229772308,
  28040638996, 32318829076, 36345360916, 40908763668, 0, 0, 0, 0, 0,
  0, 28078973253, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 41391572342, 43789866886, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572327, 43789866631, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 43789866856,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2019926547, 0, 2556797459, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586973271
]⟩

private def group29_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19138577187343, group29_pathWords23, 3, [2, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group29_pathWords23.checked 19138577187343 = true from checked_of_cells (cells := group29_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w788, some w7458, none, some w228, some w50, none, none, none, some w25,
  none, some w731, some w8031, none, some w227, some w56, none, none, none, none, some w27, none,
  none, none, some w550, none, none, none, none, none, none, some w31, some w944, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w342, some w14, none, none, none,
  some w353, none, none, none, some w1570, some w349, some w15, some w1343, some w9258, some w913, some w363, some w88,
  none, none, none, some w1431, some w111, some w1354, some w9259, some w881, some w1167, some w93, none, none,
  none, none, some w1687, some w82, some w7351, some w997, some w7939, some w1009, none, none, none, none,
  none, some w1816, some w86, none, some w1057, none, none, none, none, none, none, none,
  some w725, some w90, none, none, none, none, none, none, none, none, none, some w781,
  some w113, some w2452, none, none, none, none, none, none, none, none, some w1576, some w114,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3950, none, none, none, none,
  some w12611, none, none, none, none, none, none, none, none, none, some w17659
]
private def group29_pathWords24 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 509115449650, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 444690940195, 509115449635,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18631729953, 23211909921, 0, 0, 0,
  40926290721, 0, 0, 0, 15729054738, 18631729938, 23211909906, 27793183762, 31819715602,
  36344959906, 40926290706, 45507564562, 0, 0, 0, 18631729683, 23211909651, 27793183763,
  31819715603, 36344959651, 40926290451, 45507564563, 0, 0, 0, 0, 23229772308,
  27793175060, 32318829076, 36345360916, 40908763668, 43790136916, 0, 0, 0, 0,
  0, 28078973253, 32373940549, 0, 41391589221, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43789866631, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164411171, 0,
  0, 0, 0, 2556797459, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2556797460
]⟩

private def group29_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19138578760207, group29_pathWords24, 3, [2, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group29_pathWords24.checked 19138578760207 = true from checked_of_cells (cells := group29_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w120, some w9439, none, some w110, some w13, none, none,
  none, some w2, none, some w119, some w9438, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  none, none, some w428, none, none, none, none, none, none, some w66, some w1557, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1716, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1844, some w2116, some w342, some w14, some w8501, some w1260, some w526,
  some w80, some w1334, none, none, some w183, some w349, some w15, some w8500, some w1259, none, some w85, some w1358,
  none, none, none, some w1431, some w111, none, none, none, some w1167, none, none, none,
  none, none, some w1968, some w168, some w9267, some w1584, some w10267, some w1130, none, none, none, none,
  none, some w2332, some w169, none, some w1160, none, none, none, none, none, none, none,
  some w336, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, some w2548, none, none, none, none, none, none, none, none, some w1904, some w161,
  none, none, none, none, none, none, none, none, none, some w1998, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w2430, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17660
]
private def group29_pathWords25 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690940705, 509115450145, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 444690940690, 509115450130, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 509115241285, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982041735, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434087473, 14049384993, 18631729953, 23211909921, 28079112993, 32374080289, 36344969761,
  40926266145, 45506446113, 0, 0, 14049315234, 18631729938, 23211909906, 28079112978, 32374080274,
  0, 40926266130, 45506446098, 0, 0, 0, 18631729683, 23211909651, 0,
  0, 0, 40926290451, 0, 0, 0, 0, 0, 23229767988,
  27793170740, 32318824756, 36345356596, 40908759348, 43507021396, 0, 0, 0, 0,
  0, 28078904133, 32373871429, 0, 41373894501, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43506751111, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877608, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751113, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2556773153, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2556797492
]⟩

private def group29_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19138585051687, group29_pathWords25, 3, [0, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group29_pathWords25.checked 19138585051687 = true from checked_of_cells (cells := group29_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w120, some w9439, none, some w110, some w13, none, none,
  none, some w2, none, some w119, some w9438, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w633, none, some w428, none, none, none, none, none, none, some w66, some w1557, none,
  none, none, none, none, none, none, none, none, some w74, none, some w812, none,
  none, none, none, none, none, none, none, some w81, some w7490, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1844, some w2116, some w342, some w14, some w8501, some w1260, some w526,
  some w80, some w1334, none, none, some w183, some w349, some w15, some w8500, some w1259, none, some w85, some w1358,
  none, none, none, some w1431, some w111, none, some w1158, none, some w1167, none, none, none,
  none, none, some w1968, some w10154, some w9267, some w1584, some w10267, none, none, none, none, none,
  none, some w2332, some w169, none, none, none, none, none, none, none, none, none,
  some w336, some w174, some w3287, some w1793, none, none, none, none, none, none, none, some w385,
  some w167, some w8591, none, none, none, none, none, none, none, none, some w1904, some w161,
  none, none, none, none, none, none, none, none, none, some w1998, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1499, none, some w2430, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2434
]
private def group29_pathWords26 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690940705, 509115450145, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 444690940690, 509115450130, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  508292636980, 0, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 509115241285, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982042215, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434087473, 14049384993, 18631729953, 23211909921, 28079112993, 32374080289, 36344969761,
  40926266145, 45506446113, 0, 0, 14049315234, 18631729938, 23211909906, 28079112978, 32374080274,
  0, 40926266130, 45506446098, 0, 0, 0, 18631729683, 23211909651, 0,
  31768289811, 0, 40926290451, 0, 0, 0, 0, 0, 23229767988,
  27788976436, 32318824756, 36345356596, 40908759348, 0, 0, 0, 0, 0,
  0, 28078904133, 32373871429, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41376045174, 43506751606, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43506751591, 0,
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

private def group29_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19138610217511, group29_pathWords26, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group29_pathWords26.checked 19138610217511 = true from checked_of_cells (cells := group29_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, some w730, some w788, none, some w1044, some w8059, some w50, none, none, none, some w9414,
  none, some w731, none, none, none, some w56, none, none, none, none, some w27, some w8676,
  some w401, none, some w550, some w461, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w12746, some w130, some w139, some w14, none, none, none,
  some w353, none, none, none, some w7844, some w7310, some w15, some w1343, some w1920, some w11416, some w363, some w88,
  none, none, none, some w7851, some w14989, some w1354, some w2169, some w10216, some w123, some w93, none, none,
  none, none, some w201, some w82, some w2291, some w997, some w3286, some w1746, none, none, none, none,
  none, some w239, some w86, none, some w18889, some w1203, none, none, none, none, none, none,
  some w232, some w90, none, none, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2799, none, none,
  none, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6072
]
private def group29_pathWords27 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 444690940210, 0, 581519383090,
  654816074290, 728121033010, 0, 0, 0, 299196965155, 0, 444690940195, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444681304660,
  517983049300, 0, 654820651540, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9568680081, 15729124673, 18630613553, 23211909921, 0, 0, 0,
  40926290721, 0, 0, 0, 15659927826, 18699810322, 23211909906, 27793183762, 32374079794,
  36345385266, 40926290706, 45507564562, 0, 0, 0, 18699810323, 24319058211, 27793183763,
  32374079779, 36345385251, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373937748, 36345360916, 40926290708, 43781748308, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 40925995941, 43790206821, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164413202, 0, 0,
  0, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2586973780
]⟩

private def group29_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001339037199, group29_pathWords27, 3, [1, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group29_pathWords27.checked 19001339037199 = true from checked_of_cells (cells := group29_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w788, none, some w1044, some w228, some w50, none, none, none, some w25,
  none, some w731, none, some w1327, some w227, some w56, none, none, none, none, some w27, some w7451,
  none, some w311, some w550, some w461, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, none,
  some w353, none, none, none, some w7844, some w8475, some w15, some w1343, some w1920, some w9328, some w363, some w88,
  none, none, none, some w8474, some w111, some w1354, some w2169, some w11454, some w1167, some w93, none, none,
  none, none, some w563, some w82, some w15108, some w997, some w3066, some w1588, none, none, none, none,
  none, some w675, some w86, some w958, none, some w1203, none, none, none, none, none, none,
  some w725, some w90, some w10269, none, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9097, none, none, none, none,
  some w611, none, none, none, none, none, none, none, none, none, some w7807
]
private def group29_pathWords28 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 0, 581519383090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 444690940195, 0,
  581519383075, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444681366100,
  0, 591147398740, 654820651540, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 0,
  40926290721, 0, 0, 0, 15659927826, 18699809074, 23211909906, 27793183762, 32374079794,
  36949094706, 40926290706, 45507564562, 0, 0, 0, 18699809059, 23211909651, 27793183763,
  32374079779, 36949094691, 40926290451, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32364505684, 36345360916, 40926290452, 43513312852, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36946712421, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 40920885846, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1168738067, 0,
  0, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2585884244
]⟩

private def group29_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19138778022415, group29_pathWords28, 3, [2, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group29_pathWords28.checked 19138778022415 = true from checked_of_cells (cells := group29_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, none, some w120, none, some w1733, none, some w13, none, none,
  none, some w19359, none, some w119, none, some w3308, none, some w12, none, none, none, some w25,
  none, some w11678, none, none, none, some w1495, none, none, none, none, some w77, some w30633,
  none, some w8697, some w428, some w8752, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w31499, none, some w7498,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1406, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2247, none, some w2495, none, some w2543, none, some w29501,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w168, none, some w1584, none, some w15419, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w174, none, some w29499, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w161,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2799, none, some w23860,
  none, some w1021, none, some w9168, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14555, none, some w9132, none, some w12645,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w17535, none, some w9172, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1595
]
private def group29_pathWords29 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 444690940705, 0, 581519485585, 0,
  728121033505, 0, 0, 0, 288191112610, 0, 444690940690, 0, 581519481250,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 444681332035, 0,
  0, 0, 696213005635, 0, 0, 0, 0, 371390554420, 436511278900,
  0, 581526164020, 654820647220, 710406640180, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 588723340150, 0, 696212993110, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 726154892920, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18699809554, 0, 27289744146, 0,
  36949095186, 0, 44362598674, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793170740, 0, 36345356596, 0, 44400415028, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36945605718, 0, 44362209398, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164413202, 0, 1705609010,
  0, 2271560466, 0, 2775025938, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737036340, 0, 2271584820, 0, 2719582004, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2299671638, 0, 2836542550, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2721339000
]⟩

private def group29_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18863900213799, group29_pathWords29, 2, [1, 3, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group29_pathWords29.checked 18863900213799 = true from checked_of_cells (cells := group29_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w788, none, some w1044, some w228, some w50, none, none, none, some w25,
  none, some w731, none, some w1327, some w227, some w56, none, none, none, none, some w27, some w782,
  none, none, some w550, some w461, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1477, some w273, none, none, none, none, some w363, some w88,
  none, none, none, some w1052, none, none, none, none, some w1167, some w93, none, none,
  none, none, none, none, none, none, some w9344, some w1588, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w23442, some w2799, none, none,
  none, none, some w12619, some w2488, none, none, none, some w2800, none, none, none, none,
  some w11155, some w5794, none, none, none, none, none, none, none, none, some w12618, some w7821,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w14739
]
private def group29_pathWords30 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 0, 581519383090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 444690940195, 0,
  581519383075, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 654820651540, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15729120274, 18648507154, 0, 0, 0,
  0, 40926290706, 45507564562, 0, 0, 0, 18648506899, 0, 0,
  0, 0, 40926290451, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 40925540884, 43513312852, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 978815250, 1164413202, 0, 0,
  0, 0, 2557846290, 2844218386, 0, 0, 0, 1164413203, 0,
  0, 0, 0, 2557846035, 2844218387, 0, 0, 0, 0,
  0, 0, 0, 0, 2557846036, 2775025940, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719242121
]⟩

private def group29_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19138778513935, group29_pathWords30, 2, [1, 2, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group29_pathWords30.checked 19138778513935 = true from checked_of_cells (cells := group29_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w788, some w1111, some w1044, some w228, some w50, none, none, none, some w25,
  none, some w731, some w1556, some w1327, some w227, some w56, none, none, none, none, some w27, some w7451,
  none, none, some w550, some w461, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, none,
  some w353, none, none, none, some w7844, some w683, some w15, some w1343, some w1920, some w11416, some w363, some w88,
  none, none, none, some w678, some w111, some w1354, some w2169, some w10216, some w1167, some w93, none, none,
  none, none, some w563, some w82, some w15108, some w997, some w3066, some w1009, none, none, none, none,
  none, some w675, some w86, none, some w1057, some w1203, none, none, none, none, none, none,
  some w725, some w90, none, none, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2800, none, none, none, none,
  none, some w10075, none, none, none, none, none, none, none, none, none, some w7821
]
private def group29_pathWords31 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 508217039410, 581519383090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 444690940195, 508217039395,
  581519383075, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444681366100,
  0, 0, 654820651540, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 0,
  40926290721, 0, 0, 0, 15659927826, 18630611250, 23211909906, 27793183762, 32374079794,
  36345385266, 40926290706, 45507564562, 0, 0, 0, 18630611235, 23211909651, 27793183763,
  32374079779, 36345385251, 40926290451, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32364505684, 36345360916, 40926290452, 43790136916, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 0, 41391589221, 43790206821, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413203, 0,
  0, 0, 0, 0, 2775025939, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2775025940
]⟩

private def group29_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19138780086799, group29_pathWords31, 3, [2, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group29_pathWords31.checked 19138780086799 = true from checked_of_cells (cells := group29_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, none, some w1328, some w38, some w11, none, none,
  none, some w2, none, some w19499, none, none, none, some w3010, none, none, none, some w30198,
  none, some w63, none, some w874, none, some w0, none, none, none, none, some w7, some w8676,
  some w384, some w10424, some w210, some w10469, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w690, some w19905,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w2133, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, none, some w7329, none, none,
  none, some w283, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5252, none, none, none, some w5586, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w192, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, some w6844, none, none, none, some w6077, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17378, none, none, none, some w11201,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3265
]
private def group29_pathWords32 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 0, 581519424145, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 444681397570, 0, 0,
  0, 726177113410, 0, 0, 0, 283898111875, 0, 444690940435, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444681304660,
  508326064420, 581526164260, 662875681060, 710406640420, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662836426870, 709780150390, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 0, 27786892321, 0, 0,
  0, 43896951841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27289727268, 0, 0, 0, 44400390436, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 1705607969, 0,
  0, 0, 2775024417, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737036580, 0, 0, 0, 2775024420, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2836603990
]⟩

private def group29_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001347424791, group29_pathWords32, 2, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group29_pathWords32.checked 19001347424791 = true from checked_of_cells (cells := group29_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, none, some w120, some w853, some w1733, none, some w13, none, none,
  none, some w30206, none, some w119, none, some w3308, none, some w12, none, none, none, some w25,
  none, some w11678, none, none, none, some w1495, none, none, none, none, some w77, some w7451,
  some w30945, some w8697, some w428, some w8752, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w31764, some w4658,
  none, none, none, none, none, none, none, some w81, none, some w6579, none, none,
  none, none, none, none, none, none, some w94, some w1406, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14907, none, some w18338, none, none,
  none, some w449, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w168, none, none, none, some w15419, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w8594, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, some w6844, none, none, none, some w6077, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14555, none, none, none, some w6865,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9172
]
private def group29_pathWords33 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 444690940705, 508219136545, 581519485585, 0,
  728121033505, 0, 0, 0, 290034395410, 0, 444690940690, 0, 581519481250,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 444681332035, 0,
  0, 0, 696213005635, 0, 0, 0, 0, 371390554420, 444681366100,
  508318292020, 581526164020, 654820647220, 710406640180, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 623480420470, 709795879030, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696212735335, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 726154892920, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18127149601, 0, 27786500641, 0, 0,
  0, 45507564593, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793170740, 0, 0, 0, 44400415028, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 43513295958, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 1705607969, 0,
  0, 0, 2775024417, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737036340, 0, 0, 0, 2721609300, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2836542550
]⟩

private def group29_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18863908471335, group29_pathWords33, 2, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group29_pathWords33.checked 18863908471335 = true from checked_of_cells (cells := group29_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w132, none, none, none, none, none,
  some w26, some w2, some w9418, some w788, some w131, some w1044, some w9487, some w50, none, none, none, some w19365,
  none, some w731, some w8685, none, some w8077, some w56, none, none, none, none, some w27, some w8676,
  some w19554, none, some w550, some w461, none, none, none, none, none, some w31, none, none,
  some w650, none, none, none, none, none, none, none, some w34, none, some w19724, none,
  none, none, none, none, none, none, none, some w39, some w9471, some w3445, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w7305, none, none, none, some w10177, none, some w363, some w88,
  none, none, none, none, none, none, some w9256, none, some w11536, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w113, some w15389, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w23438, none, none, none,
  some w9998, none, some w7802, some w12684, none, none, none, none, none, none, some w10009, none,
  some w611, some w17839, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2871, some w936, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25311
]
private def group29_pathWords34 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 508224447265, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 371384752690, 444690940210, 508224447250, 581519383090,
  662875685170, 728121033010, 0, 0, 0, 311223292195, 0, 444690940195, 508326068515,
  0, 662875685155, 728121032995, 0, 0, 0, 0, 371390558740, 444681304660,
  508319373700, 0, 654820651540, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 623368292470, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 653927884135, 700643296615, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15659926546, 0, 0, 0, 31770379282,
  0, 40926290706, 45507564562, 0, 0, 0, 0, 0, 0,
  31770379283, 0, 41429730323, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41391572327, 43781735783, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 978618642, 0, 0, 0,
  2017829650, 0, 2554700562, 2775024658, 0, 0, 0, 0, 0,
  0, 2023379987, 0, 2557891603, 2775024659, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586920295, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2775024665
]⟩

private def group29_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001355813391, group29_pathWords34, 2, [1, 2, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group29_pathWords34.checked 19001355813391 = true from checked_of_cells (cells := group29_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w30065, none, some w3, none, some w120, some w8687, none, some w8736, some w13, none, none,
  some w30141, some w2, some w10386, some w119, some w8686, some w1559, some w8735, some w12, none, none, none, some w19365,
  none, some w30703, none, none, none, none, none, none, none, none, none, some w8676,
  some w19554, some w8697, some w31761, some w8752, none, none, none, none, none, some w30699, none, none,
  none, some w15734, none, none, none, none, none, none, some w31029, none, some w19724, some w4658,
  none, none, none, none, none, none, none, some w31267, none, some w3445, none, none,
  none, none, none, none, none, none, none, some w1406, none, none, none, none,
  none, none, none, none, none, some w32688, none, none, none, none, none, none,
  none, none, none, none, none, some w2591, none, none, none, some w8491, none, none,
  some w80, some w7983, none, none, none, none, none, some w8490, none, none, some w85, some w7982,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w28257, some w5581, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w29518, none, none,
  none, none, none, none, none, none, none, none, none, some w23321, none, none,
  none, some w149, none, none, some w5218, some w17841, none, none, none, none, none, some w312,
  none, none, some w7802, some w9168, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w24511, some w9172, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group29_pathWords35 : PathTable 10 := ⟨#[
  0, 151539571345, 0, 298089816865, 0, 444690940705, 508326069025, 0, 662875685665,
  728121033505, 0, 0, 225609885970, 298089816850, 371384887570, 444690940690, 508326069010, 581519517970,
  662875685650, 728121033490, 0, 0, 0, 311223292195, 0, 444602159395, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 444681304660,
  508319373700, 581526164020, 623368300420, 710406640180, 0, 0, 0, 0, 0,
  444599507365, 0, 0, 0, 726154905445, 0, 0, 0, 0,
  0, 0, 516522351190, 0, 623368292470, 709795879030, 0, 0, 0,
  0, 0, 0, 0, 567776224615, 0, 700643296615, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 726154892920, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 710406320665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9468016785, 0, 0, 0, 27289731873, 0, 0,
  40926266145, 44400395041, 0, 0, 0, 0, 0, 27289731858, 0,
  0, 40926266130, 44400395026, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 38984304758, 43790206038, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44400395033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 598034577, 0, 0, 0, 1737073441, 0,
  0, 2554700577, 2775024689, 0, 0, 0, 0, 0, 1737073426,
  0, 0, 2554700562, 2775025938, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2435008630, 2836542550, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group29_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001355813415, group29_pathWords35, 2, [0, 1, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group29_pathWords35.checked 19001355813415 = true from checked_of_cells (cells := group29_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w788, none, some w1044, some w228, some w50, none, none, none, some w25,
  none, some w731, none, some w1327, some w227, some w56, none, none, none, none, some w27, some w7451,
  some w699, none, some w550, some w461, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w7844, some w683, none, none, none, none, some w363, some w88,
  none, none, none, some w678, none, none, none, none, some w1167, some w93, none, none,
  none, none, none, none, none, none, some w3066, some w1588, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3644, some w2064, none, none,
  none, none, some w398, some w9168, none, none, none, some w4748, none, none, none, none,
  some w611, some w10075, none, none, none, none, none, none, none, none, some w17655, some w7821,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1992
]
private def group29_pathWords36 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 0, 581519383090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 444690940195, 0,
  581519383075, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444681366100,
  508292641300, 0, 654820651540, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15659927826, 18630611250, 0, 0, 0,
  0, 40926290706, 45507564562, 0, 0, 0, 18630611235, 0, 0,
  0, 0, 40926290451, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 40926290452, 43513312852, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983061522, 1166648082, 0, 0,
  0, 0, 2557891602, 2775025938, 0, 0, 0, 1166647827, 0,
  0, 0, 0, 2557891603, 2775025939, 0, 0, 0, 0,
  0, 0, 0, 0, 2556047892, 2775025940, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866697
]⟩

private def group29_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19138811544079, group29_pathWords36, 2, [1, 2, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group29_pathWords36.checked 19138811544079 = true from checked_of_cells (cells := group29_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w788, some w7458, some w1044, none, some w50, none, none, none, none,
  none, some w731, some w8031, none, none, some w56, none, none, none, none, some w27, some w8676,
  some w30957, none, some w550, some w461, none, none, none, none, none, some w31, some w944, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2965, some w130, some w342, some w14, none, none, none,
  some w353, none, none, none, some w1570, some w349, some w15, some w1343, some w9258, some w11416, some w363, some w88,
  none, none, none, some w678, none, some w1354, some w9259, some w10216, some w123, some w93, none, none,
  none, none, some w1687, some w82, some w7351, some w997, some w7939, some w1746, none, none, none, none,
  none, some w1816, some w86, none, none, some w1203, none, none, none, none, none, none,
  some w232, some w90, none, none, none, none, none, none, none, none, none, some w268,
  some w113, some w2452, none, none, none, none, none, none, none, none, some w1576, some w114,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2799, none, none,
  some w12548, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w9122
]
private def group29_pathWords37 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 509115449650, 581519383090,
  0, 728121033010, 0, 0, 0, 0, 0, 444690940195, 509115449635,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444681304660,
  509105814100, 0, 654820651540, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573000513, 15729124673, 18631729953, 23211909921, 0, 0, 0,
  40926290721, 0, 0, 0, 15729054738, 18631729938, 23211909906, 27793183762, 31819715602,
  36345385266, 40926290706, 45507564562, 0, 0, 0, 18630611235, 0, 27793183763,
  31819715603, 36345385251, 40926265635, 45507564563, 0, 0, 0, 0, 23229772308,
  27793175060, 32318829076, 36345360916, 40908763668, 43781748308, 0, 0, 0, 0,
  0, 28078973253, 32373940549, 0, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43789866631, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164413202, 0, 0,
  2019926802, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1985622548
]⟩

private def group29_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001406145039, group29_pathWords37, 3, [1, 3, 6]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group29_pathWords37.checked 19001406145039 = true from checked_of_cells (cells := group29_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w24, some w2994, some w517, some w937, some w120, none, some w1209, some w110, some w13, none, none,
  some w26, some w516, some w824, some w119, none, some w1208, some w4425, some w12, none, none, none, some w608,
  some w3557, some w1084, none, some w255, some w19766, some w56, none, none, none, none, some w27, none,
  none, none, some w550, none, none, none, none, none, none, some w31, none, none,
  none, some w825, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w12806, some w1156, some w5812, some w1260, some w526,
  some w80, some w449, none, none, some w18037, some w10122, some w1174, some w1845, some w1259, some w15184, some w85, some w88,
  none, none, none, some w18154, some w111, some w1354, some w11374, some w12992, some w1167, some w93, none, none,
  none, none, some w563, some w82, none, some w997, some w3066, none, none, none, none, none,
  none, some w675, some w86, none, none, some w5855, none, none, none, none, none, none,
  some w725, some w90, none, some w1770, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w14650,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1868
]
private def group29_pathWords38 : PathTable 10 := ⟨#[
  0, 182946518065, 225896192545, 315804197665, 371390167585, 444690940705, 0, 581526176545, 654820260385,
  728121033505, 0, 0, 251665994770, 315804197650, 371390559250, 444690940690, 0, 581526176530,
  654820652050, 728121033490, 0, 0, 0, 315804197395, 371390554435, 444684673555, 0,
  581519909395, 654820647235, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 19737762337, 23211885345, 27792783905, 32374080289, 36344969761,
  40926266145, 45507564593, 0, 0, 14118512034, 19737762354, 23211885330, 27793175570, 32374080274,
  36345361426, 40926266130, 45507564562, 0, 0, 0, 19737762339, 23211909651, 27793183763,
  32367813139, 36345386003, 40926290451, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 36345360916, 40926290452, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 0, 0, 43508139877, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 43789883510, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2303042067, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587121272
]⟩

private def group29_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19140657037871, group29_pathWords38, 3, [2, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group29_pathWords38.checked 19140657037871 = true from checked_of_cells (cells := group29_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w13265, some w15509, some w517, none, some w602, none, some w70, none, none, none, none,
  some w10374, some w516, none, some w601, some w19544, some w69, some w19732, some w11773, none, none, none, some w608,
  none, some w1084, some w19543, some w255, some w19731, some w13483, none, none, none, none, some w15533, none,
  some w30946, none, some w598, none, none, none, none, none, none, some w15560, none, none,
  none, none, none, none, none, none, none, none, some w15593, none, some w31796, none,
  none, none, none, none, none, none, none, some w15612, none, some w8746, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6585, none, none, none, none, none, none,
  none, none, none, none, none, some w18019, some w12775, some w12806, some w14, some w26888, some w4347, some w4592,
  some w353, none, none, none, none, some w26306, some w15, some w9238, some w4346, some w903, some w363, some w11605,
  none, none, none, some w26307, some w111, some w26889, some w11374, some w2542, some w1167, some w10350, none, none,
  none, none, some w14974, some w26838, some w27230, none, some w2449, some w1009, none, none, none, none,
  none, some w15028, some w15090, none, some w1057, none, none, none, none, none, none, none,
  some w18460, some w15145, some w28361, some w11573, none, none, none, none, none, none, none, some w18541,
  some w28447, some w19049, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w11549, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w8390, none, none,
  some w17618, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w24639
]
private def group29_pathWords39 : PathTable 10 := ⟨#[
  0, 153163753345, 217588262785, 315804197665, 0, 444684673825, 0, 581519909665, 0,
  0, 0, 0, 251596797970, 315804197650, 0, 444684673810, 508225393570, 581519909650,
  637105869730, 727013884210, 0, 0, 0, 315804197395, 0, 444684673555, 508225393315,
  581519909395, 637105869475, 727013884195, 0, 0, 0, 0, 371381709460, 0,
  508319373460, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444549212485, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 515717633110, 0, 637168392310, 0, 0, 0, 0,
  0, 0, 0, 0, 554900735335, 0, 700642313575, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700642190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11429832577, 15724799873, 19737762337, 23211909921, 27792792097, 32367813409, 36344994337,
  40926290721, 0, 0, 0, 0, 19769227282, 23211909906, 27792792114, 32367813394,
  36344994354, 40926290706, 45438367762, 0, 0, 0, 19769227283, 23211909651, 27792792099,
  32367813139, 36344994339, 40926290451, 45438367763, 0, 0, 0, 0, 23211354772,
  27784325716, 31769893012, 0, 41374217812, 43790136916, 0, 0, 0, 0,
  0, 27784292677, 32232352069, 0, 41391589221, 0, 0, 0, 0,
  0, 0, 0, 32231822422, 34681295958, 39822956662, 43790144598, 0, 0,
  0, 0, 0, 0, 0, 34672821607, 40822285671, 43512317287, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43512194377, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1699324435, 0, 0, 2488694803, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2551392854
]⟩

private def group29_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19140659134983, group29_pathWords39, 3, [2, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group29_pathWords39.checked 19140659134983 = true from checked_of_cells (cells := group29_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w517, some w1228, some w602, some w132, some w70, some w19734, none, none, none,
  some w26, some w516, some w1227, some w601, some w131, some w69, some w19733, some w50, none, none, none, none,
  none, some w731, some w8685, some w5616, some w8077, some w56, none, none, none, none, some w27, none,
  none, none, some w550, none, none, none, none, none, none, some w31, none, none,
  some w650, some w825, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w9471, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w11241, some w130, some w5522, some w14, some w4776, some w4347, some w1818,
  some w353, none, none, none, some w7305, some w5800, some w15, some w5809, some w4346, some w12991, some w363, some w88,
  none, none, none, none, some w3146, some w1354, some w9256, some w12992, some w11536, some w93, none, none,
  none, none, some w201, some w82, none, some w997, some w3286, none, none, none, none, none,
  none, some w239, some w86, none, some w4814, some w1542, none, none, none, none, none, none,
  some w232, some w90, some w13092, some w1770, none, none, none, none, none, none, none, some w268,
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
private def group29_pathWords40 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 315804197665, 371385279265, 444684673825, 508224447265, 581519909665, 637926744865,
  0, 0, 0, 251665994770, 315804197650, 371385279250, 444684673810, 508224447250, 581519909650,
  637926744850, 728121033010, 0, 0, 0, 0, 0, 444690940195, 508326068515,
  581526176035, 662875685155, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 653927884135, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9568680001, 15729124673, 19451454241, 23211909921, 27787633441, 32367813409, 36344994353,
  40926290721, 0, 0, 0, 15659926546, 19451454226, 23211909906, 27787633426, 32367813394,
  36345386002, 40926290706, 45507564562, 0, 0, 0, 0, 23211884835, 27793183763,
  31770379283, 36345386003, 41429730323, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36345360916, 40926290708, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 41390737253, 43789879141, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40870492758, 43789883510, 0, 0,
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

private def group29_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19003234861583, group29_pathWords40, 3, [1, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group29_pathWords40.checked 19003234861583 = true from checked_of_cells (cells := group29_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w24, some w2994, some w30261, some w30421, some w120, some w8687, some w1209, some w8736, some w13, none, none,
  none, none, none, some w119, some w8686, some w1208, some w8735, some w12, none, none, none, some w608,
  some w5603, some w1084, some w921, some w255, some w31797, none, none, none, none, none, some w77, none,
  none, none, some w428, none, none, none, none, none, none, some w66, none, none,
  some w1910, some w1151, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w11731, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w10108, some w11251, some w12806, some w1156, some w8491, some w1260, some w4592,
  some w80, some w7983, none, none, some w18037, none, some w1174, some w8490, some w1259, some w27787, some w85, some w7982,
  none, none, none, some w10121, some w111, some w10152, some w11374, some w2542, some w1167, none, none, none,
  none, none, some w264, some w168, none, some w1584, some w2603, none, none, none, none, none,
  none, some w308, some w169, none, some w4004, some w2451, none, none, none, none, none, none,
  some w336, some w174, some w13093, some w2818, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24129, none, some w10041, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2434
]
private def group29_pathWords41 : PathTable 10 := ⟨#[
  0, 182946518065, 225896192545, 315804197425, 371385279025, 444690940705, 508326069025, 581526176545, 662875685665,
  728121033505, 0, 0, 0, 0, 0, 444690940690, 508326069010, 581526176530,
  662875685650, 728121033490, 0, 0, 0, 315804197395, 371385278995, 444684673555, 508224446995,
  581519909395, 637926744595, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 661982054245, 696108287845, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 653960324455, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11364959281, 14100617761, 19737762337, 23211885345, 27289731873, 32374080289, 36344994337,
  40926266145, 44400395041, 0, 0, 14118512034, 0, 23211885330, 27289731858, 32374080274,
  36345386034, 40926266130, 44400395026, 0, 0, 0, 19451453971, 23211909651, 27787633171,
  32367813139, 36344994339, 40926290451, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36345356596, 40926290484, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 41376057189, 43506763621, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40872520278, 43506767990, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2022988321,
  0, 2557893153, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586002791
]⟩

private def group29_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18865795908135, group29_pathWords41, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group29_pathWords41.checked 18865795908135 = true from checked_of_cells (cells := group29_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w517, none, some w602, none, some w70, none, none, none, none,
  some w26, some w516, none, some w601, none, some w69, none, some w50, none, none, none, none,
  none, some w731, none, some w5616, none, some w56, none, none, none, none, some w27, some w8676,
  none, some w31420, some w550, some w461, none, none, none, none, none, some w31, none, none,
  none, some w825, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w6586, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w12746, some w130, some w18155, some w14, some w26890, some w4347, some w1818,
  some w353, none, none, none, some w7844, some w683, some w15, some w1343, some w4346, some w12991, some w363, some w88,
  none, none, none, some w678, some w3146, some w1354, some w2169, some w12992, some w123, some w93, none, none,
  none, none, some w201, some w82, some w15106, some w997, some w3286, some w1746, none, none, none, none,
  none, some w239, some w86, none, none, some w1203, none, none, none, none, none, none,
  some w232, some w90, none, some w1770, none, none, none, none, none, none, none, some w268,
  some w113, some w10324, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2799, none, none,
  none, some w12579, none, some w9168, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6403, none, some w7821,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group29_pathWords42 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 315804197665, 0, 444684673825, 0, 581519909665, 0,
  0, 0, 0, 251665994770, 315804197650, 0, 444684673810, 0, 581519909650,
  0, 728121033010, 0, 0, 0, 0, 0, 444690940195, 0,
  581526176035, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444681304660,
  0, 581525774740, 654820651540, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700643038840, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9568680081, 15729124673, 19737762353, 23211909921, 27792792113, 32367813409, 36344994353,
  40926290721, 0, 0, 0, 15659927826, 18630611250, 23211909906, 27793183762, 32367813394,
  36345386002, 40926290706, 45507564562, 0, 0, 0, 18630611235, 23211884835, 27793183763,
  32374079779, 36345386003, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32364444244, 36345360916, 40926290708, 43781748308, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 43789883510, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43790189927, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164413202, 0, 0,
  0, 2303042322, 0, 2775025938, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271585044, 0, 2775025940, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group29_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19003486519823, group29_pathWords42, 3, [1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group29_pathWords42.checked 19003486519823 = true from checked_of_cells (cells := group29_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w241, some w704, some w120, none, some w6559, some w13409, some w13, none, none,
  none, some w240, none, some w119, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w5888,
  some w265, some w1092, some w428, some w6220, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, some w1304,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w25891, some w25985, some w2665, some w2492, some w1025, some w1260, some w15177,
  some w80, some w19161, none, none, some w183, some w2878, some w2491, some w1043, some w1259, some w12986, some w85, some w19160,
  none, none, none, some w158, some w111, some w7875, none, some w1217, some w1167, none, none, none,
  none, none, some w264, some w168, some w11377, some w1584, some w2603, some w11556, none, none, none, none,
  none, some w308, some w169, some w7905, some w13109, some w9366, none, none, none, none, none, none,
  some w27364, some w174, none, some w3169, none, none, none, none, none, none, none, some w27980,
  some w167, some w2450, none, none, none, none, none, none, none, none, some w28396, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9965,
  none, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w25326
]
private def group29_pathWords43 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 299196965665, 361691126305, 444690940705, 0, 581486090785, 654818171425,
  728121033505, 0, 0, 0, 299196965650, 0, 444690940690, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444686016820,
  517981943380, 581525184820, 654820647220, 696110254420, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 696108030070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11368166961, 14621956641, 18681914145, 24319058721, 27792851745, 32374080289, 36342880801,
  40926266145, 44451717921, 0, 0, 14049315234, 18681914130, 24319058706, 27792851730, 32374080274,
  36342880674, 40926266130, 44451717906, 0, 0, 0, 18630613539, 23211909651, 27792876051,
  0, 36345324051, 40926290451, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32369156404, 36345356596, 40926290484, 43543660884, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36342672021, 40926122661, 43506890901, 0, 0, 0,
  0, 0, 0, 32369156406, 36945605718, 0, 43541436534, 0, 0,
  0, 0, 0, 0, 0, 36870165351, 41373877607, 43506751879, 0,
  0, 0, 0, 0, 0, 0, 0, 40166831736, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1130732065, 0, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2778232372
]⟩

private def group29_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18867926618663, group29_pathWords43, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group29_pathWords43.checked 18867926618663 = true from checked_of_cells (cells := group29_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w788, none, none, some w228, some w50, none, none, none, some w25,
  none, some w731, none, none, some w227, some w56, none, none, none, none, some w27, some w3558,
  none, some w689, some w550, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, some w2748, none, some w350,
  some w353, none, none, none, none, some w8475, some w15, some w2807, some w1920, some w360, some w363, some w88,
  none, none, none, some w8474, some w111, some w7875, some w2169, some w1217, some w1167, some w93, none, none,
  none, none, some w563, some w82, some w6920, some w997, some w3066, some w13178, none, none, none, none,
  none, some w675, some w86, some w958, none, none, none, none, none, none, none, none,
  some w725, some w90, some w10269, some w9383, none, none, none, none, none, none, none, some w781,
  some w113, some w2172, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1385, none, none,
  none, some w11216, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w11235
]
private def group29_pathWords44 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 0, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 444690940195, 0,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444686021140,
  0, 581525189140, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 27792876321, 0, 36345324321,
  40926290721, 0, 0, 0, 0, 18699809074, 23211909906, 27792876306, 32374079794,
  36345324306, 40926290706, 45507564562, 0, 0, 0, 18699809059, 23211909651, 27792876051,
  32374079779, 36345324051, 40926290451, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32369160724, 36345360916, 40926290452, 43790076244, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36946712421, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 40920885846, 43790076246, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43789867399, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1737073171, 0, 0, 0, 2841014563, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844202070
]⟩

private def group29_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19142804554255, group29_pathWords44, 3, [2, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group29_pathWords44.checked 19142804554255 = true from checked_of_cells (cells := group29_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w120, none, none, some w110, some w13, none, none,
  none, some w2, none, some w119, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w5888,
  none, some w1092, some w428, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, some w1304,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2248, some w14, some w1025, some w1260, some w2446,
  some w80, some w449, none, none, some w183, some w2247, some w15, some w1043, some w1259, some w2543, some w85, some w204,
  none, none, none, some w158, some w111, some w7875, none, some w1217, some w1167, none, none, none,
  none, none, some w264, some w168, some w11377, some w1584, some w2603, some w11547, none, none, none, none,
  none, some w308, some w169, some w1218, none, none, none, none, none, none, none, none,
  some w336, some w174, some w9342, some w9367, none, none, none, none, none, none, none, some w385,
  some w167, some w2450, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3507,
  none, some w6047, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4311
]
private def group29_pathWords45 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690940705, 0, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 444690940690, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444686016820,
  0, 581525184820, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 696108030070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18699809569, 23211909921, 27792851745, 32374080289, 36949095201,
  40926266145, 45507564593, 0, 0, 14049315234, 18699809554, 23211909906, 27792851730, 32374080274,
  36949095186, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27792876051,
  0, 36345324051, 40926290451, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32369156404, 36345356596, 40926290484, 43506960724, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945606501, 0, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40922851926, 43506960726, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43506751879, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1167618849, 0, 1704489761, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704599860
]⟩

private def group29_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19142804652583, group29_pathWords45, 3, [0, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group29_pathWords45.checked 19142804652583 = true from checked_of_cells (cells := group29_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w120, none, none, some w110, some w13, none, none,
  none, some w2, none, some w119, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w5888,
  none, some w1092, some w428, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1245, none, some w1304,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w1899, some w274, some w14, some w1025, some w1260, some w350,
  some w80, some w973, none, none, some w183, some w273, some w15, some w1043, some w1259, some w360, some w85, some w993,
  none, none, none, some w1052, some w111, some w7875, none, some w1217, some w1167, none, none, none,
  none, none, some w1599, some w8492, some w11377, some w1584, some w8575, none, none, none, none, none,
  none, some w308, some w169, none, none, none, none, none, none, none, none, none,
  some w336, some w174, some w2762, some w3169, none, none, none, none, none, none, none, some w1521,
  some w167, some w2450, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1822, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4305,
  none, some w5770, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9986
]
private def group29_pathWords46 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690940705, 0, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 444690940690, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444686016820,
  0, 581525184820, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 0, 696108030070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 14050433569, 18648507169, 23211909921, 27792851745, 32374080289, 36345324321,
  40926266145, 45507494689, 0, 0, 14049315234, 18648507154, 23211909906, 27792851730, 32374080274,
  36345324306, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27792876051,
  0, 36345324051, 40926290451, 0, 0, 0, 0, 0, 23498203444,
  27742839092, 32369156404, 36345356596, 40925536564, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373877622, 43541436534, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 43506751879, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1165531681, 0, 1733927713, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1733959988
]⟩

private def group29_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19142805045799, group29_pathWords46, 3, [0, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group29_pathWords46.checked 19142805045799 = true from checked_of_cells (cells := group29_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w788, some w1111, none, none, some w50, none, none, none, none,
  none, some w731, none, none, none, some w56, none, none, none, none, some w27, some w3558,
  none, some w689, some w550, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w9194, some w130, some w139, some w14, some w2748, none, some w350,
  some w353, none, none, none, some w7306, some w11260, some w15, some w2807, some w1920, some w360, some w363, some w88,
  none, none, none, some w14900, none, some w1354, some w2169, none, some w123, some w93, none, none,
  none, none, some w201, some w82, some w6920, some w997, some w3286, some w1009, none, none, none, none,
  none, some w239, some w86, none, some w1057, none, none, none, none, none, none, none,
  some w232, some w90, some w28401, some w4380, none, none, none, none, none, none, none, some w268,
  some w113, some w11574, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w7975, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6837, none, some w312,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3646
]
private def group29_pathWords47 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 508217039410, 0,
  0, 728121033010, 0, 0, 0, 0, 0, 444690940195, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444686021140,
  0, 581525189140, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9572804481, 15729124673, 18630613553, 23211909921, 27792876321, 0, 36345324321,
  40926290721, 0, 0, 0, 15725918226, 17590278706, 23211909906, 27792876306, 32374079794,
  36345324306, 40926290706, 45507564562, 0, 0, 0, 17590278563, 0, 27793183763,
  32374079779, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32369160724, 36345360916, 40926290708, 43790136916, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 41391589221, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40167938166, 43776317558, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43790144871, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43790136921, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164411186, 0, 1737073426,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704604180
]⟩

private def group29_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19005367665167, group29_pathWords47, 3, [1, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group29_pathWords47.checked 19005367665167 = true from checked_of_cells (cells := group29_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w8663, none, some w120, some w853, none, none, some w13, none, none,
  none, none, none, some w119, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w5888,
  none, some w1092, some w428, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, some w1304,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w7841, some w7303, some w14907, some w1282, some w1025, some w1260, some w5014,
  some w80, some w2302, none, none, some w183, some w12781, none, some w1043, some w1259, none, some w85, some w2397,
  none, none, none, some w158, some w111, some w7875, none, some w1217, some w1167, none, none, none,
  none, none, some w264, some w168, some w11377, some w1584, some w2603, some w1130, none, none, none, none,
  none, some w308, some w169, none, some w1160, none, none, none, none, none, none, none,
  some w336, some w174, some w28397, some w3169, none, none, none, none, none, none, none, some w385,
  some w167, some w9368, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w7965, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, some w6844, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4311
]
private def group29_pathWords48 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 290034391585, 0, 444690940705, 508219136545, 0, 0,
  728121033505, 0, 0, 0, 0, 0, 444690940690, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444686016820,
  0, 581525184820, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 696108030070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11430950961, 15156484641, 18127149601, 23211909681, 27792851745, 32374080289, 36345324081,
  40926266145, 45456261921, 0, 0, 14049315234, 18127149474, 0, 27792851730, 32374080274,
  0, 40926266130, 45456261906, 0, 0, 0, 18630613539, 23211909651, 27792876051,
  0, 36345324051, 40926290451, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32369156404, 36345356596, 40926290484, 43507021396, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 41373894501, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40166832246, 43541436534, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43507029351, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507021401, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 1705607969, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704599860
]⟩

private def group29_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18867935003175, group29_pathWords48, 3, [0, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group29_pathWords48.checked 18867935003175 = true from checked_of_cells (cells := group29_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w2356, none, some w2554, some w132, none, none, none, none, none,
  some w26, some w2355, none, some w2553, some w131, none, some w9487, some w50, none, none, none, none,
  none, some w731, some w8685, none, some w8077, some w56, none, none, none, none, some w27, some w3558,
  none, some w689, some w550, none, none, none, none, none, none, some w31, none, none,
  some w650, none, none, none, none, none, none, none, some w34, none, some w31813, some w1170,
  none, none, none, none, none, none, none, some w39, some w9471, some w9498, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w7014, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w7305, none, none, some w5809, some w4344, none, none, some w88,
  none, none, none, none, none, some w1354, some w9256, none, none, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w232, none, none, some w13176, none, none, none, none, none, none, none, none,
  none, some w19075, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w23443, none, none, some w312,
  some w9998, none, none, some w12684, none, none, none, none, none, some w17382, some w10009, none,
  none, some w17839, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w24095, none, none, some w25059, none, none, none, none,
  none, none, none, none, none, some w936
]
private def group29_pathWords49 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 311223231265, 0, 444602098465, 508224447265, 0, 0,
  0, 0, 0, 251665994770, 311223231250, 0, 444602098450, 508224447250, 0,
  662875685170, 728121033010, 0, 0, 0, 0, 0, 444690940195, 508326068515,
  0, 662875685155, 728121032995, 0, 0, 0, 0, 371390558740, 444686021140,
  0, 581525189140, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 642686994550, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 653927884135, 700638074215, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700638066265,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15659926546, 0, 0, 27787633426, 32285238034,
  0, 0, 45507564562, 0, 0, 0, 0, 0, 27793183763,
  31770379283, 0, 0, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 0, 0, 43789879638, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 43776513383, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 978945042, 0, 0, 1737073426,
  2017829650, 0, 0, 2775024658, 0, 0, 0, 0, 0,
  1737053203, 2023379987, 0, 0, 2775024659, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2017540694, 0, 0, 2736032086, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2736866663
]⟩

private def group29_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19005382345231, group29_pathWords49, 2, [1, 2, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group29_pathWords49.checked 19005382345231 = true from checked_of_cells (cells := group29_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w788, none, some w1044, none, some w50, none, none, none, none,
  none, some w731, none, none, none, some w56, none, none, none, none, some w27, some w3558,
  none, some w689, some w550, some w461, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w12746, some w130, some w139, some w14, some w2748, none, some w350,
  some w353, none, none, none, some w7844, some w683, some w15, some w2807, some w1920, some w360, some w363, some w88,
  none, none, none, some w678, none, some w1354, some w2169, some w10216, some w123, some w93, none, none,
  none, none, some w201, some w82, some w6920, some w997, some w3286, some w1746, none, none, none, none,
  none, some w239, some w86, none, none, some w1203, none, none, none, none, none, none,
  some w232, some w90, none, some w4380, none, none, none, none, none, none, none, some w268,
  some w113, some w2172, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2799, none, some w312,
  none, none, none, some w9168, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3646, none, none, none, some w7821,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12659
]
private def group29_pathWords50 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 0, 581519383090,
  0, 728121033010, 0, 0, 0, 0, 0, 444690940195, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444686021140,
  0, 581525189140, 654820651540, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9568680081, 15729124673, 18630613553, 23211909921, 27792876321, 0, 36345324321,
  40926290721, 0, 0, 0, 15659927826, 18630611250, 23211909906, 27792876306, 32374079794,
  36345324306, 40926290706, 45507564562, 0, 0, 0, 18630611235, 0, 27793183763,
  32374079779, 36345385251, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32369160724, 36345360916, 40926290708, 43781748308, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 43776317558, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43789867399, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164413202, 0, 1737073426,
  0, 0, 0, 2775025938, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704604180, 0, 0, 0, 2775025940, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2736887926
]⟩

private def group29_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19005634003471, group29_pathWords50, 3, [1, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group29_pathWords50.checked 19005634003471 = true from checked_of_cells (cells := group29_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w517, none, some w602, none, some w70, none, none, none, none,
  some w26, some w516, some w3702, some w601, none, some w69, some w228, some w50, none, none, none, some w608,
  some w3864, some w1084, none, some w255, some w227, some w56, none, none, none, none, some w27, some w3558,
  none, some w689, some w550, none, none, none, none, none, none, some w31, none, none,
  none, some w825, none, none, none, none, none, none, some w34, none, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w7015, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w12806, some w14, some w2748, some w4347, some w350,
  some w353, none, none, none, none, some w10122, some w15, some w2807, some w4346, some w360, some w363, some w88,
  none, none, none, some w18154, some w111, some w7875, some w11374, some w1217, some w1167, some w93, none, none,
  none, none, some w563, some w82, some w6920, some w997, some w3066, none, none, none, none, none,
  none, some w675, some w86, none, none, some w5855, none, none, none, none, none, none,
  some w725, some w90, none, some w1770, none, none, none, none, none, none, none, some w781,
  some w113, some w8602, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w23596, none, none, none, some w14650,
  none, none, none, none, none, none, none, none, none, some w14654
]
private def group29_pathWords51 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 315804197665, 0, 444684673825, 0, 581519909665, 0,
  0, 0, 0, 251665994770, 315804197650, 371390157730, 444684673810, 0, 581519909650,
  654820250530, 728121033010, 0, 0, 0, 315804197395, 371390157475, 444684673555, 0,
  581519909395, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444686021140,
  0, 581525189140, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700638123640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 19737762337, 23211909921, 27792876321, 32367813409, 36345324321,
  40926290721, 0, 0, 0, 0, 19737762354, 23211909906, 27792876306, 32367813394,
  36345324306, 40926290706, 45507564562, 0, 0, 0, 19737762339, 23211909651, 27792876051,
  32367813139, 36345324051, 40926290451, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32369160724, 36345360916, 40926290452, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 0, 0, 43508139877, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 43789883510, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43789882727, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1233610147, 0,
  0, 0, 2303042067, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2304389652
]⟩

private def group29_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19144952005135, group29_pathWords51, 3, [2, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group29_pathWords51.checked 19144952005135 = true from checked_of_cells (cells := group29_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w788, some w3191, some w9451, some w228, some w50, none, none, none, some w25,
  none, some w731, some w3190, some w11709, some w227, some w56, none, none, none, none, some w27, none,
  some w9440, none, some w550, none, none, none, none, none, none, some w31, none, some w846,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, some w3983, none,
  some w353, none, none, none, none, some w51, some w15, some w1343, some w4154, some w10221, some w363, some w88,
  none, none, none, some w158, some w111, some w1354, some w7892, some w12995, some w1167, some w93, none, none,
  none, none, some w563, some w82, some w18491, some w997, some w3066, none, none, none, none, none,
  none, some w675, some w1402, some w5555, none, none, none, none, none, none, none, none,
  some w725, some w90, none, none, none, none, none, none, none, none, none, some w781,
  some w113, some w6164, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4534, none, none, some w6056, none,
  none, none, none, none, none, none, none, none, some w9122
]
private def group29_pathWords52 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 517918167970, 581593022770,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 444690940195, 517918167715,
  581593022755, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517918568980, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 32369910561, 0,
  40926290721, 0, 0, 0, 0, 18630613554, 23211909906, 27793183762, 32369910546,
  36349563922, 40926290706, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27793183763,
  32369910291, 36349563923, 40926290451, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32369910292, 36345360916, 40926290452, 0, 0, 0, 0, 0,
  0, 27793170757, 31837069637, 36349550917, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43507870087, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164550675, 0,
  0, 2023117843, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1985622548
]⟩

private def group29_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19147099488783, group29_pathWords52, 3, [2, 3, 6]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group29_pathWords52.checked 19147099488783 = true from checked_of_cells (cells := group29_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w120, some w603, some w358, some w110, some w13, none, none,
  none, some w2, none, some w119, none, some w357, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  some w1509, some w3193, some w428, none, none, none, none, none, none, some w66, none, some w416,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w209, some w14, some w1601, some w902, some w8541,
  some w80, some w141, none, none, some w183, some w51, some w15, some w1600, some w917, some w8540, some w85, some w142,
  none, none, none, some w158, some w111, none, some w7892, none, some w1167, none, none, none,
  none, none, some w264, some w168, some w12943, some w1584, some w2603, none, none, none, none, none,
  none, some w752, some w1480, some w4792, none, none, none, none, none, none, none, none,
  some w862, some w174, none, none, none, none, none, none, none, none, none, some w1053,
  some w167, some w6506, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, none, some w250, some w772, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w9132, some w17627, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6861
]
private def group29_pathWords53 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690940705, 517918177825, 581593023265, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 444690940690, 0, 581593023250,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  517918564660, 581592814420, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 581592814405, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630613537, 23211909921, 27793183521, 32369885985, 36349563681,
  40926266145, 45507564321, 0, 0, 14049315234, 18630613554, 23211909906, 27793183506, 32369885970,
  36349563666, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 0,
  32369910291, 0, 40926290451, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32369910324, 36345356596, 40926290484, 0, 0, 0, 0, 0,
  0, 27793170741, 31837000517, 36349550901, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 43506821511, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 0,
  2271560481, 2557891361, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271584820, 2522489140, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586007160
]⟩

private def group29_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19147099489063, group29_pathWords53, 3, [0, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group29_pathWords53.checked 19147099489063 = true from checked_of_cells (cells := group29_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w120, some w603, some w358, some w110, some w13, none, none,
  none, some w2, none, some w119, none, some w357, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w30780,
  some w1509, some w426, some w428, some w4863, none, none, none, none, none, some w66, none, some w416,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w25890, some w26005, some w26220, some w14, some w2388, some w902, some w2446,
  some w80, some w29526, none, none, some w183, some w26219, some w15, some w2495, some w917, some w2543, some w85, some w29525,
  none, none, none, some w158, some w111, none, some w7892, none, some w1167, none, none, none,
  none, none, some w264, some w168, some w12943, some w1584, some w2603, some w7411, none, none, none, none,
  none, some w308, some w1480, some w2755, none, some w6953, none, none, none, none, none, none,
  some w336, some w174, some w9342, none, none, none, none, none, none, none, none, some w27991,
  some w167, some w2763, none, none, none, none, none, none, none, none, some w28408, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, none, none, some w6417, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17627
]
private def group29_pathWords54 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690940705, 517918177825, 581593023265, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 444690940690, 0, 581593023250,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 453239712340,
  517918564660, 591129704020, 654820647220, 696111371860, 0, 0, 0, 0, 0,
  444690731845, 0, 581592814405, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11365091121, 14908021281, 18699678497, 23211909921, 27289744161, 32369885985, 36949095201,
  40926266145, 44402504481, 0, 0, 14049315234, 18699678482, 23211909906, 27289744146, 32369885970,
  36949095186, 40926266130, 44402504466, 0, 0, 0, 18630613539, 23211909651, 0,
  32369910291, 0, 40926290451, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32369910324, 36345356596, 40926290484, 43544778324, 0, 0, 0, 0,
  0, 27793171269, 31837000517, 36349551429, 0, 43506960741, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40922851926, 0, 0, 0,
  0, 0, 0, 0, 0, 36882227511, 41373877607, 43541424519, 0,
  0, 0, 0, 0, 0, 0, 0, 40359826296, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 0,
  0, 2589356833, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2522489140
]⟩

private def group29_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19147099619879, group29_pathWords54, 3, [0, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group29_pathWords54.checked 19147099619879 = true from checked_of_cells (cells := group29_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, none, some w120, some w31063, some w358, none, some w13, none, none,
  none, none, none, some w119, some w31062, some w357, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w1509, none, some w428, none, none, none, none, none, none, some w66, some w6990, some w416,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1716, some w799, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1844, some w2116, some w209, some w1282, some w8501, some w902, some w27636,
  some w80, some w1334, none, none, some w183, none, none, some w8500, some w917, some w27635, some w85, some w1358,
  none, none, none, some w1431, some w111, none, some w7892, none, some w1167, none, none, none,
  none, none, some w1968, some w168, some w9267, some w1584, some w10267, none, none, none, none, none,
  none, some w2332, some w1480, some w10203, none, none, none, none, none, none, none, none,
  some w336, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, some w2548, none, none, none, none, none, none, none, none, some w1904, some w161,
  none, none, none, none, none, none, none, none, none, some w1998, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9095,
  none, none, some w1499, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w11104
]
private def group29_pathWords55 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 444690940705, 517168513825, 581593023265, 0,
  728121033505, 0, 0, 0, 0, 0, 444690940690, 517168513810, 581593023250,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517918564660, 0, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 517168304965, 581592814405, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982041735, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434087473, 14049384993, 18630613537, 23211909681, 28079112993, 32369885985, 36132176673,
  40926266145, 45506446113, 0, 0, 14049315234, 0, 0, 28079112978, 32369885970,
  36132176658, 40926266130, 45506446098, 0, 0, 0, 18631729683, 23211909651, 0,
  32369910291, 0, 40926290451, 0, 0, 0, 0, 0, 23229767988,
  27793170740, 32318824756, 36345356596, 40908759348, 0, 0, 0, 0, 0,
  0, 28078904133, 31837000517, 36131967813, 0, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43506751111, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877608, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751113, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164483105, 0, 0, 2019902241,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1985618228
]⟩

private def group29_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18872288690727, group29_pathWords55, 3, [0, 3, 6]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group29_pathWords55.checked 18872288690727 = true from checked_of_cells (cells := group29_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w120, none, some w1859, some w110, some w13, none, none,
  none, some w2, none, some w119, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  none, some w19673, some w428, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1093, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w369, some w14, some w15049, some w1260, some w914,
  some w80, some w982, none, none, some w183, some w377, some w15, some w15048, some w1259, some w988, some w85, some w1015,
  none, none, none, some w1269, some w111, none, none, some w15218, some w1167, none, none, none,
  none, none, some w1617, some w168, none, some w1584, some w18842, none, none, none, none, none,
  none, some w1870, some w169, some w1848, none, none, none, none, none, none, none, none,
  some w1977, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7766,
  none, none, none, some w250, some w2327, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3956, some w24628, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1868
]
private def group29_pathWords56 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690940705, 0, 590395750945, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 444690940690, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 590396137780, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 18630681377, 23211909921, 27810677537, 32374080289, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315234, 18630681362, 23211909906, 27810677522, 32374080274,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 23211909651, 0,
  0, 36899758611, 40926290451, 0, 0, 0, 0, 0, 23212990772,
  27793170740, 0, 36345356596, 40640323892, 0, 0, 0, 0, 0,
  0, 27810468677, 32373871429, 36400403269, 0, 0, 0, 0, 0,
  0, 0, 0, 32650638422, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164417569, 0, 0, 0,
  2271560481, 2539995937, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2275025204, 2540020276, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587121272
]⟩

private def group29_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19155689423399, group29_pathWords56, 3, [0, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group29_pathWords56.checked 19155689423399 = true from checked_of_cells (cells := group29_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w2086, none, none, none, none, none, none, none, none,
  some w26, some w2085, none, some w30776, some w7458, some w31297, none, some w50, none, none, none, none,
  none, some w30775, some w8031, some w31296, none, some w56, none, none, none, none, some w6978, none,
  some w31192, some w7468, some w550, none, none, none, none, none, none, some w6987, some w944, some w6996,
  none, none, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, some w7012, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w6583, none, none, none, none, none, none,
  none, none, none, none, none, some w3384, some w130, some w369, some w4142, none, some w15136, some w3993,
  some w353, none, none, none, some w1740, some w377, some w4141, some w26965, some w15135, some w3992, some w363, some w88,
  none, none, none, none, none, some w26966, some w9259, some w27633, some w123, some w93, none, none,
  none, none, some w1900, some w10160, some w7351, some w997, some w7936, none, none, none, none, none,
  none, some w2019, some w86, some w1978, none, none, none, none, none, none, none, none,
  some w2121, some w90, none, none, none, none, none, none, none, none, none, some w268,
  some w113, some w2452, none, none, none, none, none, none, none, none, some w1576, some w114,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6838, none, none,
  none, some w4314, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w24246
]
private def group29_pathWords57 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298105545505, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298105545490, 0, 448717472050, 509115449650, 577566490930,
  0, 728121033010, 0, 0, 0, 0, 0, 448717472035, 509115449635,
  577566490915, 0, 728121032995, 0, 0, 0, 0, 371642216980, 0,
  521945100820, 590396142100, 654820651540, 0, 0, 0, 0, 0, 0,
  448717332805, 509115310405, 577566351685, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 700637866135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637866105,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9572934977, 15729124673, 18630681377, 23227638561, 0, 32621568801, 36899758881,
  40926290721, 0, 0, 0, 15728006162, 18630681362, 23227638546, 28044842002, 32621568786,
  36899758866, 40926290706, 45507564562, 0, 0, 0, 0, 0, 28044842003,
  31819715603, 36097905683, 40926265635, 45507564563, 0, 0, 0, 0, 23212995092,
  28044833300, 32318829076, 36345360916, 40640328212, 0, 0, 0, 0, 0,
  0, 27810537797, 32373940549, 36400472389, 0, 0, 0, 0, 0,
  0, 0, 0, 32651744342, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43789866631, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164417586, 0, 0,
  0, 2271585042, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2254058004
]⟩

private def group29_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19018317578767, group29_pathWords57, 3, [1, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group29_pathWords57.checked 19018317578767 = true from checked_of_cells (cells := group29_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w788, none, some w1044, none, some w50, none, none, none, none,
  none, some w731, none, none, none, some w56, none, none, none, none, some w27, some w8676,
  none, some w7468, some w550, some w461, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3384, some w130, some w369, some w14, none, none, some w3993,
  some w353, none, none, none, some w1740, some w377, some w15, some w1343, some w1920, some w3992, some w363, some w88,
  none, none, none, some w678, none, some w1354, some w2169, some w2758, some w123, some w93, none, none,
  none, none, some w1900, some w82, some w15106, some w997, some w7936, some w1746, none, none, none, none,
  none, some w2019, some w86, some w1978, none, some w1203, none, none, none, none, none, none,
  some w2121, some w90, none, none, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6060, some w24629, some w7821,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24520, some w1141, none, none, none, none, none, none, none, none,
  none, some w10062
]
private def group29_pathWords58 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 0, 581519383090,
  0, 728121033010, 0, 0, 0, 0, 0, 444690940195, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444681304660,
  0, 590396142100, 654820651540, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9572934977, 15729124673, 18630681377, 23211909921, 0, 0, 36899758881,
  40926290721, 0, 0, 0, 15728006162, 18630681362, 23211909906, 27793183762, 32374079794,
  36899758866, 40926290706, 45507564562, 0, 0, 0, 18630611235, 0, 27793183763,
  32374079779, 36899733795, 40926265635, 45507564563, 0, 0, 0, 0, 23212995092,
  27793175060, 32364444244, 36345360916, 40640328212, 43781748308, 0, 0, 0, 0,
  0, 27810537797, 32373940549, 36400472389, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32651744342, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2275029524, 2540020500, 2775025940, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2436519544,
  2736019064, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736019065
]⟩

private def group29_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19018518905359, group29_pathWords58, 3, [3, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group29_pathWords58.checked 19018518905359 = true from checked_of_cells (cells := group29_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w517, none, some w602, none, some w70, none, none, none, none,
  some w26, some w516, some w3702, some w601, none, some w69, some w228, some w50, none, none, none, some w608,
  some w3864, some w1084, none, some w255, some w227, some w56, none, none, none, none, some w27, none,
  none, some w7468, some w550, none, none, none, none, none, none, some w31, none, none,
  none, some w825, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w18151, some w14, some w15047, some w4347, some w15192,
  some w353, none, none, none, some w1740, some w18150, some w15, some w18363, some w4346, some w18642, some w363, some w88,
  none, none, none, some w26296, some w111, some w26909, some w11374, some w27824, some w1167, some w93, none, none,
  none, none, some w1900, some w82, none, some w997, some w7936, none, none, none, none, none,
  none, some w2019, some w86, some w1978, none, some w5855, none, none, none, none, none, none,
  some w2121, some w90, none, some w1770, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w14650,
  none, some w4323, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2529
]
private def group29_pathWords59 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 315804197665, 0, 444684673825, 0, 581519909665, 0,
  0, 0, 0, 251665994770, 315804197650, 371390157730, 444684673810, 0, 581519909650,
  654820250530, 728121033010, 0, 0, 0, 315804197395, 371390157475, 444684673555, 0,
  581519909395, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 590396142100, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 19719889697, 23211909921, 27804410657, 32367813409, 36394345249,
  40926290721, 0, 0, 0, 15728006162, 19719889682, 23211909906, 27804410642, 32367813394,
  36394345234, 40926290706, 45507564562, 0, 0, 0, 19719889427, 23211909651, 27804410387,
  32367813139, 36394344979, 40926290451, 45507564563, 0, 0, 0, 0, 23212995092,
  27793175060, 0, 36345360916, 40640328212, 0, 0, 0, 0, 0,
  0, 27810537797, 32373940549, 36400472389, 0, 43508139877, 0, 0, 0,
  0, 0, 0, 32651744342, 36946711638, 0, 43789883510, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2303042067, 0, 2843104275, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2719241848
]⟩

private def group29_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19157836907023, group29_pathWords59, 3, [2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group29_pathWords59.checked 19157836907023 = true from checked_of_cells (cells := group29_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w1488, some w1, some w1235, some w415, some w1262, none, none, some w152, some w11, none, none,
  some w26, some w1234, some w769, some w1261, none, none, some w151, some w50, none, none, none, none,
  some w195, some w63, none, none, some w2462, some w0, none, none, none, none, some w27, some w4637,
  none, none, some w550, some w397, none, none, none, none, none, some w1471, none, none,
  none, none, none, none, none, none, none, none, some w1492, none, none, none,
  none, none, none, none, none, none, none, some w1493, none, none, none, none,
  none, none, none, none, none, none, some w1530, none, none, none, none, none,
  none, none, none, none, none, some w1563, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w3524, some w14, some w1601, some w1976, some w290,
  some w353, some w141, none, none, some w17, some w2249, some w15, some w1600, some w1975, some w292, some w363, some w142,
  none, none, none, none, some w1598, some w554, some w424, some w3840, some w16, some w93, none, none,
  none, none, some w201, some w82, some w9278, some w997, some w684, some w1276, none, none, none, none,
  none, some w7876, some w2445, none, none, none, none, none, none, none, none, none,
  some w7895, some w2602, none, none, none, none, none, none, none, none, none, some w8556,
  some w2345, none, none, none, none, none, none, none, none, none, some w8588, some w2347,
  none, none, none, none, none, none, none, none, none, some w8611, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1615
]
private def group29_pathWords60 : PathTable 10 := ⟨#[
  0, 157463045425, 251665994785, 320385471265, 371390562865, 444690879265, 0, 0, 654820287265,
  728121033265, 0, 0, 251665994770, 320385471250, 371390562610, 444690879250, 0, 0,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562835, 444690940435, 0,
  0, 654820655635, 728121033235, 0, 0, 0, 0, 371390558740, 444690936340,
  0, 0, 654820651540, 728121029140, 0, 0, 0, 0, 0,
  444690866485, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517984097110, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591164159335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662533527160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 704931784585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 20024091953, 23211909921, 27793183521, 32374018849, 36344996641,
  40926290721, 45507564321, 0, 0, 15729124674, 20024091954, 23211909906, 27793183506, 32374018834,
  36344996626, 40926290706, 45507564306, 0, 0, 0, 0, 23211910163, 27793179155,
  32374080019, 36345365011, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32374075924, 36345360916, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27793178933, 32374006069, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32374002518, 36947759958, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36947703143, 41408345447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41407436408, 44058236536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44043691913, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2557891346
]⟩

private def group29_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19550826414879, group29_pathWords60, 3, [1, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group29_pathWords60.checked 19550826414879 = true from checked_of_cells (cells := group29_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w632, some w1, some w241, some w3555, some w231, some w2361, none, some w152, some w11, none, none,
  none, some w240, some w3554, none, some w2360, none, some w151, none, none, none, none, none,
  some w195, some w63, none, none, some w2462, some w0, none, none, none, none, some w125, none,
  some w145, none, some w122, none, none, none, none, none, none, some w4, some w4643, none,
  some w31934, some w18, none, none, none, none, none, none, some w225, none, none, none,
  none, none, none, none, none, none, none, some w331, none, none, none, none,
  none, none, none, none, none, none, some w567, none, none, none, none, none,
  none, none, none, none, none, some w909, none, none, none, none, none, none,
  none, none, none, none, none, some w4560, some w6089, some w2881, some w2492, some w987, some w3161, some w2983,
  some w353, some w41, none, none, some w17, some w2880, some w2491, none, some w3160, some w2982, some w363, none,
  none, none, none, none, some w1024, some w554, some w424, some w3840, some w16, some w92, none, none,
  none, none, some w4772, some w22, some w7359, some w3845, some w1325, some w165, none, none, none, none,
  none, some w87, some w21, some w6140, some w160, some w475, none, none, none, none, none, none,
  some w5007, some w3406, none, none, none, none, none, none, none, none, none, some w5021,
  some w3168, none, none, none, none, none, none, none, none, none, some w6504, some w2990,
  none, none, none, none, none, none, none, none, none, some w6524, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w14534, none, none, none, some w7810, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4121
]
private def group29_pathWords61 : PathTable 10 := ⟨#[
  0, 156138763825, 251665994785, 299196965665, 363621475105, 444690940465, 517984314145, 0, 654820287265,
  728121033265, 0, 0, 0, 299196965650, 363621475090, 0, 517984314130, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 444690940435, 0,
  0, 654820655635, 728121033235, 0, 0, 0, 0, 389104939300, 0,
  517985415460, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 517984097125, 0, 654817961125, 728120889925, 0, 0, 0, 0,
  0, 0, 517985280310, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591183090535, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662836426360, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 709778171785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9841440305, 14621975585, 20024091425, 24319058721, 27793183777, 32374088481, 36947976993,
  40926290721, 45507564577, 0, 0, 15729124674, 20024091410, 24319058706, 0, 32374088466,
  36947976978, 40926290706, 0, 0, 0, 0, 0, 23211910179, 27793179155,
  32374080019, 36345365011, 40926265875, 45507564579, 0, 0, 0, 0, 24319058724,
  27793174820, 32374088484, 36949078308, 40926290724, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947759973, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32374006070, 36948943158, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36947759975, 41427276647, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41408345720, 44361135736,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44058240905, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1519941169, 0, 0,
  0, 2588238625, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557882949
]⟩

private def group29_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19550826418711, group29_pathWords61, 3, [0, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group29_pathWords61.checked 19550826418711 = true from checked_of_cells (cells := group29_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w231, some w9443, none, some w4423, some w11, none, none,
  some w26, some w2, some w136, some w788, some w15609, none, some w4422, some w50, none, none, none, none,
  some w5605, some w63, some w5895, none, none, some w0, none, none, none, none, some w27, none,
  none, none, some w550, none, none, none, none, none, none, some w31, some w833, none,
  some w5906, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w987, some w12951, some w7907,
  some w353, some w41, none, none, some w1478, some w359, some w15, some w1343, some w15126, some w8532, some w363, some w88,
  none, none, none, none, some w18246, some w1354, some w424, some w9327, some w16, some w445, none, none,
  none, none, some w201, some w82, none, some w997, some w3286, none, none, none, none, none,
  none, some w239, some w86, some w2339, some w18896, none, none, none, none, none, none, none,
  some w1420, some w90, none, none, none, none, none, none, none, none, none, some w1645,
  some w113, none, none, none, none, none, none, none, none, none, some w1768, some w114,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w11050, none, some w829, none,
  some w17412, none, none, none, none, none, none, none, some w8383, none, some w10009, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2204
]
private def group29_pathWords62 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 444690940465, 517985419825, 0, 654819304225,
  728121033265, 0, 0, 251665994770, 298089816850, 362514326290, 444690940210, 517985419570, 0,
  654819304210, 728121033010, 0, 0, 0, 0, 389104943635, 444690940435, 517985419795,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 0, 654819070885, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27793183777, 32374088737, 36344013601,
  40926290721, 45507564577, 0, 0, 15729124370, 18916942610, 23211909906, 27793183762, 32374088722,
  36344013586, 40926290706, 45507564562, 0, 0, 0, 0, 24319058963, 27793183763,
  32374080019, 36949082643, 40926265875, 45507559955, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36345360916, 40926290708, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946711653, 40926188453, 0, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572600, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070274, 0, 1450744370, 0,
  1984275218, 0, 0, 0, 0, 0, 0, 0, 1416071587,
  0, 2023379987, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371077
]⟩

private def group29_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001070608927, group29_pathWords62, 3, [1, 2, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group29_pathWords62.checked 19001070608927 = true from checked_of_cells (cells := group29_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group29_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w13314, some w120, some w13355, none, some w4423, some w13, none, none,
  none, some w2, some w13313, some w119, some w13354, none, some w4422, some w12, none, none, none, none,
  some w5605, some w63, some w5895, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w122, none, none, none, none, none, none, some w4, some w211, none,
  some w5906, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w448, some w1260, some w13050,
  some w80, some w1275, none, none, some w17, some w359, some w15, some w4779, some w1259, some w13049, some w85, some w1349,
  none, none, none, none, some w10134, some w1321, some w424, some w9327, some w16, some w445, none, none,
  none, none, some w73, some w22, none, some w502, some w1325, none, none, none, none, none,
  none, some w87, some w21, some w871, some w11486, none, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3257, some w829, none,
  none, none, some w14723, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724, none, none, none, some w10042, none,
  none, none, none, none, none, none, none, none, some w7279
]
private def group29_pathWords63 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 389104943905, 444690940705, 517985420065, 0, 654819304225,
  728121033505, 0, 0, 0, 298089816850, 389104943890, 444690940690, 517985420050, 0,
  654819304210, 728121033490, 0, 0, 0, 0, 389104943635, 444690940435, 517985419795,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 654819070885, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27793175585, 32374080289, 36949082913,
  40926266145, 45507560225, 0, 0, 15729124674, 18916942610, 23211909906, 27793183794, 32374080274,
  36949082898, 40926266130, 45507560210, 0, 0, 0, 0, 24319058979, 27793183779,
  32374080019, 36949082643, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36345360676, 40926290724, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650213, 40926192549, 0, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1182308914, 1450744370, 0,
  0, 0, 2589344530, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372, 0, 0, 0, 2557893172, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2586911845
]⟩

private def group29_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001070608951, group29_pathWords63, 3, [1, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group29_pathWords63.checked 19001070608951 = true from checked_of_cells (cells := group29_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch77 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group29_seed0, group29_seed1, group29_seed2, group29_seed3, group29_seed4, group29_seed5, group29_seed6, group29_seed7, group29_seed8, group29_seed9, group29_seed10, group29_seed11, group29_seed12, group29_seed13, group29_seed14, group29_seed15, group29_seed16, group29_seed17, group29_seed18, group29_seed19, group29_seed20, group29_seed21, group29_seed22, group29_seed23, group29_seed24, group29_seed25, group29_seed26, group29_seed27, group29_seed28, group29_seed29, group29_seed30, group29_seed31, group29_seed32, group29_seed33, group29_seed34, group29_seed35, group29_seed36, group29_seed37, group29_seed38, group29_seed39, group29_seed40, group29_seed41, group29_seed42, group29_seed43, group29_seed44, group29_seed45, group29_seed46, group29_seed47, group29_seed48, group29_seed49, group29_seed50, group29_seed51, group29_seed52, group29_seed53, group29_seed54, group29_seed55, group29_seed56, group29_seed57, group29_seed58, group29_seed59, group29_seed60, group29_seed61, group29_seed62, group29_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group30_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w231, none, none, some w152, some w11, none, none,
  some w26, some w2, some w769, some w788, none, none, some w151, some w50, none, none, none, none,
  some w195, some w63, none, none, some w2462, some w0, none, none, none, none, some w27, some w782,
  none, none, some w550, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w1466, some w290,
  some w4602, some w41, none, none, some w1477, some w273, some w15, some w303, some w1920, some w292, some w5030, some w88,
  none, none, none, none, some w5526, some w554, some w424, some w3840, some w16, some w333, none, none,
  none, none, some w1582, some w82, none, some w997, some w9344, none, none, none, none, none,
  none, some w239, some w86, none, none, none, none, none, none, none, none, none,
  some w232, some w90, some w3166, none, none, none, none, none, none, none, none, some w1552,
  some w113, none, none, none, none, none, none, none, none, none, some w1745, some w114,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14474, none, none, none,
  none, none, some w12619, none, none, none, none, none, none, none, none, none,
  some w11154
]
private def group30_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 444690940465, 0, 0, 654820287265,
  728121033265, 0, 0, 251665994770, 298089816850, 371390562610, 444690940210, 0, 0,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562835, 444690940435, 0,
  0, 654820655635, 728121033235, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 32374080049, 36344996641,
  40925176609, 45507564577, 0, 0, 15729120274, 18648507154, 23211909906, 27238441746, 32374079794,
  36344996626, 40925176594, 45507564562, 0, 0, 0, 0, 23498211859, 27793179155,
  32374080019, 36345365011, 40926265875, 45507494419, 0, 0, 0, 0, 23498207764,
  27793175060, 0, 36345360916, 40925540884, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41391572342, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070018, 0, 0, 0,
  0, 0, 2557846290, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2557821459
]⟩

private def group30_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19550826938911, group30_pathWords0, 3, [1, 2, 8]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group30_pathWords0.checked 19550826938911 = true from checked_of_cells (cells := group30_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w592, some w120, none, none, some w4427, some w13, none, none,
  none, some w2, some w591, some w119, none, none, some w4426, some w12, none, none, none, none,
  some w195, some w63, none, none, some w2462, some w0, none, none, none, none, some w7, some w155,
  none, none, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w6454, some w1142, some w1260, some w5268,
  some w80, some w973, none, none, some w17, some w273, some w6453, some w1128, some w1259, some w5267, some w85, some w993,
  none, none, none, none, some w5526, some w554, some w424, some w3840, some w16, some w333, none, none,
  none, none, some w432, some w22, none, some w502, some w4367, none, none, none, none, none,
  none, some w87, some w21, none, none, none, none, none, none, none, none, none,
  some w96, some w23, some w1250, none, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w7778, some w23885,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1614
]
private def group30_pathWords1 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390563105, 444690940705, 0, 0, 654820655905,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 444690940690, 0, 0,
  654820655890, 728121033490, 0, 0, 0, 0, 371390562835, 444690940435, 0,
  0, 654820655635, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23498212129, 27793179425, 32374080289, 36345365281,
  40926266145, 45507494689, 0, 0, 15729124674, 18648507154, 23498212114, 27793179410, 32374080274,
  36345365266, 40926266130, 45507494674, 0, 0, 0, 0, 23498211859, 27793179155,
  32374080019, 36345365011, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 36345360676, 40925540644, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390589302, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1468637970, 1733968658,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073477
]⟩

private def group30_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19550826938935, group30_pathWords1, 3, [1, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group30_pathWords1.checked 19550826938935 = true from checked_of_cells (cells := group30_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w1488, some w1, some w1235, some w415, some w1262, none, none, some w152, some w11, none, none,
  none, some w1234, none, some w1261, none, none, some w151, none, none, none, none, none,
  some w195, some w63, none, none, some w2462, some w0, none, none, none, none, some w7, some w852,
  none, none, some w122, some w67, none, none, none, none, none, some w1471, none, none,
  none, none, none, none, none, none, none, none, some w1492, some w11724, none, none,
  none, none, none, none, none, none, none, some w1493, none, none, none, none,
  none, none, none, none, none, none, some w1530, none, none, none, none, none,
  none, none, none, none, none, some w1563, none, none, none, none, none, none,
  none, none, none, none, none, some w12754, some w414, some w11286, some w14, some w1601, some w1976, some w290,
  some w4602, some w141, none, none, some w17, some w11285, some w15, some w1600, some w1975, some w292, some w5030, some w142,
  none, none, none, none, some w5526, some w554, some w424, some w3840, some w16, some w333, none, none,
  none, none, some w432, some w22, some w2021, some w502, some w162, some w1626, none, none, none, none,
  none, some w3529, some w2445, none, none, none, none, none, none, none, none, none,
  some w3533, some w2602, some w18984, none, none, none, none, none, none, none, none, some w13045,
  some w2345, none, none, none, none, none, none, none, none, none, some w13146, some w2347,
  none, none, none, none, none, none, none, none, none, some w13196, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w17284,
  none, none, none, none, some w772, some w2114, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w9150, some w3819,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25245
]
private def group30_pathWords2 : PathTable 10 := ⟨#[
  0, 157463045425, 251665994785, 320385471265, 371390562865, 444690879265, 0, 0, 654820287265,
  728121033265, 0, 0, 0, 320385471250, 0, 444690879250, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 444690940435, 0,
  0, 654820655635, 728121033235, 0, 0, 0, 0, 371390558500, 444690936100,
  0, 0, 654820651300, 728121028900, 0, 0, 0, 0, 0,
  444690866485, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517984097110, 591164159350, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591164159335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662533527160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 704931784585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9841440049, 15729120289, 20024087329, 23211909921, 27793183521, 32374018849, 36344996641,
  40925176609, 45507564321, 0, 0, 15729124674, 20024087314, 23211909906, 27793183506, 32374018834,
  36344996626, 40925176594, 45507564306, 0, 0, 0, 0, 23498211859, 27793179155,
  32374080019, 36345365011, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 32374075684, 36345360676, 40926261540, 45507490084, 0, 0, 0, 0,
  0, 27793179189, 32374006069, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32374006614, 36947759958, 41408345462, 0, 0, 0,
  0, 0, 0, 0, 0, 36947759959, 41408345447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41408345464, 44058236536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44058236809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1251505457, 0, 0, 0,
  0, 2557891361, 2844218145, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557817124, 2844218148, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2753779593
]⟩

private def group30_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19550826939159, group30_pathWords2, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group30_pathWords2.checked 19550826939159 = true from checked_of_cells (cells := group30_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w592, some w120, some w4848, none, some w4427, some w13, none, none,
  none, some w2, some w591, some w119, some w4847, none, some w4426, some w12, none, none, none, none,
  some w195, some w63, some w2511, none, some w2462, some w0, none, none, none, none, some w7, none,
  some w112, none, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w18346, some w1260, some w5268,
  some w80, some w41, none, none, some w17, some w51, some w15, some w18345, some w1259, some w5267, some w85, some w204,
  none, none, none, none, some w1024, some w18344, some w424, some w3840, some w16, some w92, none, none,
  none, none, some w73, some w3657, some w956, some w502, some w1325, none, none, none, none, none,
  none, some w87, some w21, none, none, none, none, none, none, none, none, none,
  some w96, some w23, some w1710, some w1069, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w5209,
  none, none, some w17656, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612
]
private def group30_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390563105, 444690940705, 508292645665, 0, 654820655905,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 444690940690, 508292645650, 0,
  654820655890, 728121033490, 0, 0, 0, 0, 371390562835, 444690940435, 508292645395,
  0, 654820655635, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27788985121, 32374080289, 36345365281,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27788985106, 32374080274,
  36345365266, 40926266130, 45507564594, 0, 0, 0, 0, 23211910179, 27788984851,
  32374080019, 36345365011, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27788980516, 31768290084, 36345360676, 40926290724, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391773814, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1736786706,
  0, 0, 2556052242, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830
]⟩

private def group30_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19550859969079, group30_pathWords3, 3, [1, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group30_pathWords3.checked 19550859969079 = true from checked_of_cells (cells := group30_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w1488, some w1, some w1235, some w415, some w1262, some w3870, none, some w152, some w11, none, none,
  none, some w1234, none, some w1261, none, none, some w151, none, none, none, none, none,
  some w195, some w63, some w2511, none, some w2462, some w0, none, none, none, none, some w7, some w852,
  some w112, none, some w122, some w67, none, none, none, none, none, some w1471, none, none,
  none, none, none, none, none, none, none, none, some w1492, none, some w11752, none,
  none, none, none, none, none, none, none, some w1493, none, none, none, none,
  none, none, none, none, none, none, some w1530, none, none, none, none, none,
  none, none, none, none, none, some w1563, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3524, some w14, some w1601, some w1976, some w290,
  some w353, some w141, none, none, some w17, some w2249, some w15, some w1600, some w1975, some w292, some w363, some w142,
  none, none, none, none, some w1024, some w18344, some w424, some w3840, some w16, some w92, none, none,
  none, none, some w73, some w3657, some w2021, some w502, some w162, some w365, none, none, none, none,
  none, some w3529, some w2445, none, none, none, none, none, none, none, none, none,
  some w3533, some w2602, some w13147, some w11588, none, none, none, none, none, none, none, some w4167,
  some w2345, none, none, none, none, none, none, none, none, none, some w4376, some w2347,
  none, none, none, none, none, none, none, none, none, some w4621, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9988,
  none, none, some w1615, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6415
]
private def group30_pathWords4 : PathTable 10 := ⟨#[
  0, 157463045425, 251665994785, 320385471265, 371390562865, 444690879265, 508292645425, 0, 654820287265,
  728121033265, 0, 0, 0, 320385471250, 0, 444690879250, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 444690940435, 508292645395,
  0, 654820655635, 728121033235, 0, 0, 0, 0, 371390558500, 444690936100,
  508292641060, 0, 654820651300, 728121028900, 0, 0, 0, 0, 0,
  444690866485, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517984097110, 0, 662533527670, 0, 0, 0, 0,
  0, 0, 0, 0, 591164159335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662533527160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 704931784585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 20024091953, 23211909921, 27793183521, 32374018849, 36344996641,
  40926290721, 45507564321, 0, 0, 15729124674, 20024091954, 23211909906, 27793183506, 32374018834,
  36344996626, 40926290706, 45507564306, 0, 0, 0, 0, 23211910179, 27788984851,
  32374080019, 36345365011, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27788980516, 32374075684, 36345360676, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793179189, 32374006069, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32374006614, 36947759958, 41408485494, 44058237046, 0, 0,
  0, 0, 0, 0, 0, 36947768679, 41408345447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41408484984, 44058236536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44060469129, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1736811282,
  0, 0, 2557891346, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2588021590
]⟩

private def group30_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19550859969303, group30_pathWords4, 3, [1, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group30_pathWords4.checked 19550859969303 = true from checked_of_cells (cells := group30_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w1774, some w5312, some w1235, none, some w1262, none, some w2559, some w152, some w5094, none, none,
  none, some w1234, none, some w1261, none, none, some w151, none, none, none, none, some w13282,
  none, none, none, some w1956, none, some w5093, none, none, none, none, some w5320, some w2157,
  none, some w9448, none, some w135, none, none, none, none, none, some w5325, none, none,
  none, none, none, none, none, none, none, none, some w5332, none, none, some w8749,
  none, none, none, none, none, none, none, some w5340, none, none, none, none,
  none, none, none, none, none, none, some w5625, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w4135, some w4562, some w12807, some w14, some w1601, some w1976, some w290,
  some w353, some w141, none, none, some w5796, some w2249, some w15, some w1600, some w1975, some w292, some w363, some w142,
  none, none, none, some w134, none, none, some w2808, some w3404, none, some w3070, none, none,
  none, none, some w6102, some w9235, some w6123, some w15182, none, some w474, none, none, none, none,
  none, some w6113, some w5818, none, none, some w588, none, none, none, none, none, none,
  some w6469, some w7915, none, some w13199, none, none, none, none, none, none, none, some w6134,
  some w5278, some w13197, none, none, none, none, none, none, none, none, some w6142, some w1485,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w9089, none, some w786,
  none, none, none, none, none, none, none, none, none, some w23599
]
private def group30_pathWords5 : PathTable 10 := ⟨#[
  0, 178365221425, 250272516385, 320385471265, 0, 444690879265, 0, 581519970865, 654820287265,
  705825378865, 0, 0, 0, 320385471250, 0, 444690879250, 0, 0,
  654820287250, 0, 0, 0, 0, 319278322195, 0, 0, 0,
  581519970835, 0, 705825378835, 0, 0, 0, 0, 371390026660, 444682287700,
  0, 581518305700, 0, 700391650900, 0, 0, 0, 0, 0,
  444682287685, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517846836310, 0, 0, 705768364150, 0, 0, 0,
  0, 0, 0, 0, 588967986535, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 627394762360, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147827761, 15659927841, 19954895137, 23211909921, 27793183521, 32374018849, 36344996641,
  40926290721, 45507564321, 0, 0, 15642032274, 20024091954, 23211909906, 27793183506, 32374018834,
  36344996626, 40926290706, 45507564306, 0, 0, 0, 18630611475, 0, 0,
  31764156947, 36345385491, 0, 44400415251, 0, 0, 0, 0, 23211877284,
  27792642900, 32365427284, 36344900004, 0, 43798525524, 0, 0, 0, 0,
  0, 27792652869, 32365427269, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32365585494, 36810499158, 0, 44343400566, 0, 0,
  0, 0, 0, 0, 0, 36813030759, 39212172647, 44110522759, 0,
  0, 0, 0, 0, 0, 0, 0, 39252678264, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 696739121, 0, 1164413217, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1247180946
]⟩

private def group30_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19551363285767, group30_pathWords5, 3, [0, 1, 3]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group30_pathWords5.checked 19551363285767 = true from checked_of_cells (cells := group30_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w1774, some w5312, some w3, none, some w2689, none, some w2561, some w152, some w5094, none, none,
  none, some w2, none, none, none, none, some w151, none, none, none, none, some w13282,
  none, some w2034, none, some w2045, none, some w5093, none, none, none, none, some w5320, some w2157,
  none, some w97, none, some w135, none, none, none, none, none, some w5325, none, none,
  none, none, none, none, none, none, none, none, some w5332, none, some w2266, none,
  none, none, none, none, none, none, none, some w5340, none, none, none, none,
  none, none, none, none, none, none, some w5625, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w4135, some w4562, some w12807, some w14, some w3974, some w6464, some w290,
  some w353, some w7980, none, none, some w5796, some w51, some w15, none, none, some w292, some w363, none,
  none, none, none, some w2286, some w3145, some w2886, some w2808, some w2760, some w6159, some w3070, none, none,
  none, none, some w6102, some w18349, some w6123, some w407, some w343, some w474, none, none, none, none,
  none, some w6113, some w5818, some w284, some w4366, some w588, none, none, none, none, none, none,
  some w6469, some w15160, some w8573, none, none, none, none, none, none, none, none, some w6134,
  some w5278, none, none, none, none, none, none, none, none, none, some w6142, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w23598, none, none, none, some w24481,
  none, none, none, none, none, none, none, none, none, some w24252
]
private def group30_pathWords6 : PathTable 10 := ⟨#[
  0, 178365221425, 250272516385, 298089816865, 0, 435043201585, 0, 591167648305, 654820287265,
  705825378865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  654820287250, 0, 0, 0, 0, 319278322195, 0, 435043201555, 0,
  591167648275, 0, 705825378835, 0, 0, 0, 0, 371390026660, 444682287700,
  0, 591146415700, 0, 700391650900, 0, 0, 0, 0, 0,
  444682287685, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517846836310, 0, 654748918870, 0, 0, 0, 0,
  0, 0, 0, 0, 588967986535, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 627394762360, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147827761, 15659927841, 19954895137, 23211909921, 27190200097, 31764156977, 36344996641,
  40926290721, 44114086177, 0, 0, 15642032274, 18630613554, 23211909906, 0, 0,
  36344996626, 40926290706, 0, 0, 0, 0, 18699809299, 22726341139, 27289743891,
  31764156947, 36949094931, 41411834387, 44400415251, 0, 0, 0, 0, 23211877284,
  27792652884, 32365427284, 36946736724, 41390601812, 43798525524, 0, 0, 0, 0,
  0, 27792652869, 32365427269, 36946650981, 40921807429, 43774478181, 0, 0, 0,
  0, 0, 0, 32365585494, 36273628246, 40921965654, 0, 0, 0,
  0, 0, 0, 0, 0, 36813030759, 39212172647, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 39252678264, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1247179283, 0,
  0, 0, 2309318435, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2267101780
]⟩

private def group30_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19551363351047, group30_pathWords6, 3, [2, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group30_pathWords6.checked 19551363351047 = true from checked_of_cells (cells := group30_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w1774, some w5312, some w3, none, some w15563, none, some w2559, some w152, some w5094, none, none,
  none, some w2, none, none, none, none, some w151, none, none, none, none, some w13282,
  none, some w10399, none, some w1956, none, some w5093, none, none, none, none, some w5320, some w2157,
  some w19546, none, none, some w135, none, none, none, none, none, some w5325, none, none,
  none, none, none, none, none, none, none, none, some w5332, none, some w19726, none,
  none, none, none, none, none, none, none, some w5340, none, none, none, none,
  none, none, none, none, none, none, some w5625, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w4135, some w4562, some w12807, some w14, some w3059, some w275, some w290,
  some w353, some w7980, none, none, some w5796, some w51, some w15, some w3151, some w289, some w292, some w363, none,
  none, none, none, some w134, none, some w15037, some w2808, some w3404, none, some w3070, none, none,
  none, none, some w6102, some w18349, some w6123, none, none, some w474, none, none, none, none,
  none, some w6113, some w5818, none, none, some w588, none, none, none, none, none, none,
  some w6469, some w7915, some w18801, none, none, none, none, none, none, none, none, some w6134,
  some w5278, some w4821, none, none, none, none, none, none, none, none, some w6142, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23430, some w1008,
  none, some w6393, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w23600, none, some w23830, none, none,
  none, none, none, none, none, none, none, some w23848
]
private def group30_pathWords7 : PathTable 10 := ⟨#[
  0, 178365221425, 250272516385, 298089816865, 0, 444617888305, 0, 581519970865, 654820287265,
  705825378865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  654820287250, 0, 0, 0, 0, 319278322195, 0, 444617888275, 0,
  581519970835, 0, 705825378835, 0, 0, 0, 0, 371390026660, 444682287700,
  508292109220, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444682287685, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517846836310, 0, 627394762870, 0, 0, 0, 0,
  0, 0, 0, 0, 588967986535, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 627394762360, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147827761, 15659927841, 19954895137, 23211909921, 27788616481, 31768290081, 36344996641,
  40926290721, 44114086177, 0, 0, 15642032274, 18630613554, 23211909906, 27788616466, 31768290066,
  36344996626, 40926290706, 0, 0, 0, 0, 18630611475, 0, 27789005331,
  31764156947, 36345385491, 0, 44400415251, 0, 0, 0, 0, 23211877284,
  27792652884, 32365427284, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27792652869, 32365427269, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32365585494, 36810499158, 39252678774, 0, 0, 0,
  0, 0, 0, 0, 0, 36813030759, 39212172647, 43774477671, 0,
  0, 0, 0, 0, 0, 0, 0, 39252678264, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 977635617, 1166648097, 0, 1736811297, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1247318547, 0,
  1699385875, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703486372
]⟩

private def group30_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19551396839943, group30_pathWords7, 3, [0, 2, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group30_pathWords7.checked 19551396839943 = true from checked_of_cells (cells := group30_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w19329, some w1, some w19370, some w4400, some w4634, none, some w2091, some w152, some w2620, none, none,
  none, some w19369, none, none, none, some w2090, some w151, some w2619, none, none, none, none,
  some w195, some w63, none, none, some w2462, some w0, none, none, none, none, some w7, none,
  none, some w3566, some w122, some w3575, none, none, none, none, none, some w4, none, none,
  none, some w3327, none, none, none, none, none, none, some w5, none, none, some w3574,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w987, some w3833, some w3841,
  some w353, some w3687, none, none, some w17, some w121, some w15, some w7874, some w3661, some w3989, some w363, some w3857,
  none, none, none, none, some w1024, some w554, some w424, some w3840, some w16, some w92, none, none,
  none, none, some w156, some w22, some w5004, some w502, some w1325, some w5294, none, none, none, none,
  none, some w191, some w21, none, none, some w8612, none, none, none, none, none, none,
  some w222, some w23, none, some w6177, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w11202
]
private def group30_pathWords8 : PathTable 10 := ⟨#[
  0, 157393848625, 251665994785, 319278322465, 371390129185, 444683932705, 0, 581519971105, 654820287265,
  705825379105, 0, 0, 0, 319278322450, 0, 0, 0, 581519971090,
  654820287250, 705825379090, 0, 0, 0, 0, 371390562835, 444690940435, 0,
  0, 654820655635, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581526171940, 654820651300, 710406648100, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 704932054885, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 709778184310, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27793183777, 31764157217, 36345385761,
  40926290721, 44400415521, 0, 0, 15729124674, 18630611730, 23211909906, 27792745794, 31764157202,
  36345385746, 40926290706, 44400415506, 0, 0, 0, 0, 23211910179, 27793179155,
  32374080019, 36345365011, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 31770358052, 36345360676, 40926290724, 44400415524, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 0, 44060739429, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 44058253430, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2775025970
]⟩

private def group30_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19551900156439, group30_pathWords8, 3, [1, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group30_pathWords8.checked 19551900156439 = true from checked_of_cells (cells := group30_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w2004, none, some w4030, some w152, some w11, none, none,
  some w26, some w2, some w769, some w2003, none, some w6202, some w151, some w50, none, none, none, none,
  some w195, some w63, none, some w2401, some w2462, some w0, none, none, none, none, some w27, some w3558,
  none, some w689, some w550, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w2748, some w4349, some w290,
  some w353, some w41, none, none, some w17, some w51, some w15, some w2807, some w4348, some w292, some w363, some w88,
  none, none, none, none, some w1598, some w368, some w424, some w3840, some w16, some w93, none, none,
  none, none, some w201, some w82, some w6920, some w997, some w3286, none, none, none, none, none,
  none, some w239, some w86, none, none, none, none, none, none, none, none, none,
  some w232, some w90, none, some w4380, none, none, none, none, none, none, none, some w268,
  some w113, some w2172, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1760
]
private def group30_pathWords9 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 444685656865, 0, 581525193265, 654820287265,
  728121033265, 0, 0, 251665994770, 298089816850, 371390562610, 444685656850, 0, 581525193010,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562835, 444690940435, 0,
  581525193235, 654820655635, 728121033235, 0, 0, 0, 0, 371390558740, 444686021140,
  0, 581525189140, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27792876321, 32368796449, 36344996641,
  40926290721, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27792876306, 32368796434,
  36344996626, 40926290706, 45507564562, 0, 0, 0, 0, 23211910163, 27792851475,
  32374080019, 36345365011, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32369160724, 36345360916, 40926290708, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 43776317558, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43789867399, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2844222786
]⟩

private def group30_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19555121381919, group30_pathWords9, 3, [1, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group30_pathWords9.checked 19555121381919 = true from checked_of_cells (cells := group30_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w592, some w120, none, some w6204, some w4427, some w13, none, none,
  none, some w2, some w591, some w119, none, some w6203, some w4426, some w12, none, none, none, none,
  some w195, some w63, none, some w2401, some w2462, some w0, none, none, none, none, some w7, some w1983,
  none, some w172, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w1025, some w1260, some w5268,
  some w80, some w41, none, none, some w17, some w51, some w15, some w1043, some w1259, some w5267, some w85, some w204,
  none, none, none, none, some w1024, some w368, some w424, some w3840, some w16, some w92, none, none,
  none, none, some w73, some w22, some w4350, some w502, some w1325, none, none, none, none, none,
  none, some w87, some w21, none, none, none, none, none, none, none, none, none,
  some w96, some w23, none, some w1377, none, none, none, none, none, none, none, some w115,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3810, some w1760, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group30_pathWords10 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390563105, 444690940705, 0, 581525193505, 654820655905,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 444690940690, 0, 581525193490,
  654820655890, 728121033490, 0, 0, 0, 0, 371390562835, 444690940435, 0,
  581525193235, 654820655635, 728121033235, 0, 0, 0, 0, 371390558500, 444686020900,
  0, 581525188900, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27792851745, 32374080289, 36345365281,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27792851730, 32374080274,
  36345365266, 40926266130, 45507564594, 0, 0, 0, 0, 23211910179, 27792851475,
  32374080019, 36345365011, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32369160484, 36345360676, 40926290724, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2557891634, 2844222786, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group30_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19555121381943, group30_pathWords10, 3, [1, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group30_pathWords10.checked 19555121381943 = true from checked_of_cells (cells := group30_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w152, none, none, none,
  some w26, some w2, some w769, some w788, some w6200, none, some w151, some w50, none, none, none, some w9414,
  some w1010, some w731, some w5893, none, some w10444, some w56, none, none, none, none, some w27, none,
  some w401, none, some w550, none, none, none, none, none, none, some w31, none, none,
  some w7485, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, none, none, some w290,
  some w353, none, none, none, none, some w7310, some w15, some w1343, some w6472, some w292, some w363, some w88,
  none, none, none, some w7851, some w1598, some w1354, some w6127, some w12990, some w11488, some w93, none, none,
  none, none, some w201, some w82, some w2291, some w997, some w3286, none, none, none, none, none,
  none, some w239, some w86, some w9285, some w10275, none, none, none, none, none, none, none,
  some w232, some w90, none, none, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17285, some w17340, none, none, none,
  some w611, none, none, none, none, none, some w17341, none, none, none, some w6072, none,
  none, none, none, none, none, none, none, none, some w24722
]
private def group30_pathWords11 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 444690940210, 517984313650, 0,
  654820287250, 728121033010, 0, 0, 0, 299196965155, 371390562595, 444690940195, 517984313635,
  0, 654820655395, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 654815935045, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 0, 0, 36344996641,
  40926290721, 0, 0, 0, 0, 18699810322, 23211909906, 27793183762, 32374019602,
  36344996626, 40926290706, 45507564562, 0, 0, 0, 18699810323, 23211910163, 27793183763,
  32374019603, 36345364771, 40926290963, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373937748, 36345360916, 40926290708, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36340644421, 40926001733, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1251505683, 1519941139,
  0, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  1519941140, 0, 0, 0, 2586973780, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557875109
]⟩

private def group30_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19550826415631, group30_pathWords11, 3, [2, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group30_pathWords11.checked 19550826415631 = true from checked_of_cells (cells := group30_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w241, some w592, some w120, some w2361, none, some w4427, some w13, none, none,
  none, some w240, some w591, some w119, some w2360, none, some w4426, some w12, none, none, none, some w25,
  none, none, none, none, some w541, none, none, none, none, none, some w77, none,
  some w265, none, some w428, none, none, none, none, none, none, some w66, none, none,
  some w4860, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2881, some w2492, some w1142, some w1260, some w5268,
  some w80, some w449, none, none, some w183, some w2880, some w2491, some w1128, some w1259, some w5267, some w85, some w204,
  none, none, none, some w158, some w111, none, none, some w957, some w1167, none, none, none,
  none, none, some w264, some w168, some w1374, some w1584, some w2603, none, none, none, none, none,
  none, some w308, some w169, some w7904, some w9345, none, none, none, none, none, none, none,
  some w336, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12478, some w14535, none,
  none, none, some w17719, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w14536, none, none, none, some w6069, none,
  none, none, none, none, none, none, none, none, some w24724
]
private def group30_pathWords12 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 299196965665, 371390563105, 444690940705, 517984314145, 0, 654820655905,
  728121033505, 0, 0, 0, 299196965650, 371390563090, 444690940690, 517984314130, 0,
  654820655890, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 0, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 654817962565, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 20024091425, 24319058721, 27793179425, 32374080289, 36345365281,
  40926266145, 45507564593, 0, 0, 14049315234, 20024091410, 24319058706, 27793179410, 32374080274,
  36345365266, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 36344996371, 40926290451, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373880404, 36345356596, 40926290484, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36342671941, 40926128709, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1251505714, 1519941170, 0,
  0, 0, 2588238610, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1519941172, 0, 0, 0, 2585867860, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557883045
]⟩

private def group30_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19413387465255, group30_pathWords12, 3, [1, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group30_pathWords12.checked 19413387465255 = true from checked_of_cells (cells := group30_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, some w152, none, none, none,
  some w26, some w2, some w769, some w788, none, some w5621, some w151, some w50, none, none, none, some w25,
  some w1010, some w731, none, some w5901, some w541, some w56, none, none, none, none, some w27, none,
  none, some w311, some w550, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w11736, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, some w290,
  some w353, none, none, none, none, some w8475, some w15, some w1343, some w1920, some w292, some w363, some w88,
  none, none, none, some w8474, some w111, some w1354, some w2169, some w957, some w1167, some w93, none, none,
  none, none, some w563, some w82, none, some w997, some w3066, none, none, none, none, none,
  none, some w675, some w86, some w958, some w18872, none, none, none, none, none, none, none,
  some w725, some w90, some w18871, none, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1385, none, none,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165
]
private def group30_pathWords13 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 444690940210, 0, 591167648050,
  654820287250, 728121033010, 0, 0, 0, 298089816595, 371390562595, 444690940195, 0,
  591167648035, 654820286995, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654734173270, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 36344996641,
  40926290721, 0, 0, 0, 0, 18699809074, 23211909906, 27793183762, 32374079794,
  36344996626, 40926290706, 45507564562, 0, 0, 0, 18699809059, 23211909651, 27793183763,
  32374079779, 36344996371, 40926290451, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 36345360916, 40926290452, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36946712421, 40920885829, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 40920851542, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1737073171, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270
]⟩

private def group30_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19688265400847, group30_pathWords13, 3, [2, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group30_pathWords13.checked 19688265400847 = true from checked_of_cells (cells := group30_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w592, some w120, none, some w1752, some w4427, some w13, none, none,
  none, some w2, some w591, some w119, none, some w1751, some w4426, some w12, none, none, none, some w25,
  none, none, none, none, some w541, none, none, none, none, none, some w77, none,
  none, some w426, some w428, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w5626, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2248, some w2250, some w1142, some w1260, some w5268,
  some w80, some w449, none, none, some w183, some w2247, some w2331, some w1128, some w1259, some w5267, some w85, some w204,
  none, none, none, some w158, some w111, none, none, some w957, some w1167, none, none, none,
  none, none, some w264, some w168, none, some w1584, some w2603, none, none, none, none, none,
  none, some w308, some w169, some w1218, some w7940, none, none, none, none, none, none, none,
  some w336, some w174, some w8574, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1021, some w24903, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1868
]
private def group30_pathWords14 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390563105, 444690940705, 0, 591167648545, 654820655905,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 444690940690, 0, 591167648530,
  654820655890, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591129704020, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654765630550, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18699809569, 22726341409, 27793179425, 32374080289, 36345365281,
  40926266145, 45507564593, 0, 0, 14049315234, 18699809554, 22726341394, 27793179410, 32374080274,
  36345365266, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 36344996371, 40926290451, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36345356596, 40926290484, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945606501, 40922851909, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40922948694, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2271560466, 2589356818, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587121272
]⟩

private def group30_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19688265499175, group30_pathWords14, 3, [1, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group30_pathWords14.checked 19688265499175 = true from checked_of_cells (cells := group30_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w592, some w120, none, some w809, some w4427, some w13, none, none,
  none, none, some w591, some w119, none, some w808, some w4426, some w12, none, none, none, some w25,
  none, some w322, none, none, some w541, none, none, none, none, none, some w77, none,
  none, none, some w428, none, none, none, none, none, none, some w66, none, some w967,
  none, none, none, none, none, none, none, none, some w74, none, some w6212, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w12845, some w1142, some w1260, some w5268,
  some w80, some w449, none, none, some w183, none, some w12844, some w1128, some w1259, some w5267, some w85, some w204,
  none, none, none, some w158, some w1120, some w1789, none, some w957, some w11483, none, none, none,
  none, none, some w264, some w168, none, some w1584, some w2603, none, none, none, none, none,
  none, some w308, some w169, some w3282, some w2299, none, none, none, none, none, none, none,
  some w336, some w174, some w28576, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1021, some w3810, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4318
]
private def group30_pathWords15 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 371390563105, 444690940705, 0, 591185527585, 654820655905,
  728121033505, 0, 0, 0, 0, 371390563090, 444690940690, 0, 591185527570,
  654820655890, 728121033490, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 591129692005, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654784408150, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 24319050529, 27793179425, 32374080289, 36345365281,
  40926266145, 45507564593, 0, 0, 14049315234, 0, 24319050514, 27793179410, 32374080274,
  36345365266, 40926266130, 45507564594, 0, 0, 0, 18630613539, 22675038739, 27186993699,
  0, 36344996371, 40924193299, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36345356596, 40926290484, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945741669, 41373878117, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40924031574, 0, 0, 0,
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
  0, 0, 0, 0, 0, 0, 0, 0, 2585867384
]⟩

private def group30_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19413387723303, group30_pathWords15, 3, [1, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group30_pathWords15.checked 19413387723303 = true from checked_of_cells (cells := group30_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, some w152, none, none, none,
  some w26, some w2, some w769, some w788, none, none, some w151, some w50, none, none, none, some w25,
  some w1010, some w731, none, none, some w541, some w56, none, none, none, none, some w27, some w782,
  none, none, some w550, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w274, some w14, some w302, none, some w290,
  some w4602, none, none, none, some w1477, some w273, some w15, some w303, some w1920, some w292, some w5030, some w88,
  none, none, none, some w1052, some w111, some w1121, some w2169, some w957, some w9343, some w93, none, none,
  none, none, some w1582, some w82, none, some w997, some w9344, none, none, none, none, none,
  none, some w675, some w86, none, none, none, none, none, none, none, none, none,
  some w725, some w90, some w3166, none, none, none, none, none, none, none, none, some w1552,
  some w113, none, none, none, none, none, none, none, none, none, some w1745, some w114,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, some w11048, some w4305,
  none, none, none, none, some w10038, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7252, none, none, none, none,
  some w11155, none, none, none, none, none, none, none, none, none, some w12618
]
private def group30_pathWords16 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 444690940210, 0, 0,
  654820287250, 728121033010, 0, 0, 0, 298089816595, 371390562595, 444690940195, 0,
  0, 654820286995, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18648507169, 23211909921, 27238441761, 0, 36344996641,
  40925176609, 0, 0, 0, 15729120274, 18648507154, 23211909906, 27238441746, 32374079794,
  36344996626, 40925176594, 45507564562, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  32374079779, 36344996371, 40925176339, 45507564563, 0, 0, 0, 0, 23498207764,
  27793175060, 0, 36345360916, 40925540884, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 41391572342, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983070017, 1165531681, 0, 0, 0,
  0, 2557846305, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1165531683, 0,
  0, 0, 0, 2557846035, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557846036
]⟩

private def group30_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19688265892367, group30_pathWords16, 3, [0, 2, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group30_pathWords16.checked 19688265892367 = true from checked_of_cells (cells := group30_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w592, some w120, none, none, some w4427, some w13, none, none,
  none, some w2, some w591, some w119, none, none, some w4426, some w12, none, none, none, some w25,
  none, none, none, none, some w541, none, none, none, none, none, some w77, some w1162,
  none, none, some w428, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1245, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w1899, some w274, some w6454, some w1142, some w1260, some w5268,
  some w80, some w973, none, none, some w183, some w273, some w6453, some w1128, some w1259, some w5267, some w85, some w993,
  none, none, none, some w1052, some w111, some w1121, none, some w957, some w9343, none, none, none,
  none, none, some w1599, some w168, none, some w1584, some w8575, none, none, none, none, none,
  none, some w308, some w169, none, none, none, none, none, none, none, none, none,
  some w336, some w174, some w2762, none, none, none, none, none, none, none, none, some w1521,
  some w167, none, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1822, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4305,
  some w3806, some w23886, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w7257, some w9986, none, none, none, none,
  none, none, none, none, none, some w1614
]
private def group30_pathWords17 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390563105, 444690940705, 0, 0, 654820655905,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 444690940690, 0, 0,
  654820655890, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 0, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 14050433569, 18648507169, 23498212129, 27793179425, 32374080289, 36345365281,
  40926266145, 45507494689, 0, 0, 14049315234, 18648507154, 23498212114, 27793179410, 32374080274,
  36345365266, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  0, 36344996371, 40925176339, 0, 0, 0, 0, 0, 23498203444,
  27793170740, 0, 36345356596, 40925536564, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373877622, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1165531681, 1468637985, 1733968673, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1468637748, 1733959988, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073477
]⟩

private def group30_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19688265892391, group30_pathWords17, 3, [0, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group30_pathWords17.checked 19688265892391 = true from checked_of_cells (cells := group30_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w152, none, none, none,
  some w26, some w2, some w769, some w788, some w6552, none, some w151, some w50, none, none, none, none,
  some w1010, some w731, some w6199, none, some w10444, some w56, none, none, none, none, some w27, none,
  none, none, some w550, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w6211, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w9193, some w130, some w139, some w14, none, none, some w290,
  some w353, none, none, none, some w7304, some w26313, some w15, some w1343, some w7344, some w292, some w363, some w88,
  none, none, none, some w26312, some w1598, some w1354, some w6465, some w12990, some w11488, some w93, none, none,
  none, none, some w201, some w82, none, some w997, some w3286, some w1009, none, none, none, none,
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
private def group30_pathWords18 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 444690940210, 508226535730, 0,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562595, 444690940195, 508226535715,
  0, 654820655395, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 653140837735, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9567561601, 15729124673, 18630613553, 23211909921, 0, 0, 36344996641,
  40926290721, 0, 0, 0, 15642032146, 19954893106, 23211909906, 27793183762, 31764158482,
  36344996626, 40926290706, 45507564562, 0, 0, 0, 19954893091, 23211910163, 27793183763,
  31764158483, 36345364771, 40926290963, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36345360916, 40926290708, 43790136916, 0, 0, 0, 0,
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

private def group30_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19550828511759, group30_pathWords18, 3, [1, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group30_pathWords18.checked 19550828511759 = true from checked_of_cells (cells := group30_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w132, none, some w152, none, none, none,
  some w26, some w2, some w769, some w788, some w131, none, some w151, some w50, none, none, none, none,
  some w1010, some w731, some w8685, none, some w8077, some w56, none, none, none, none, some w27, none,
  none, none, some w550, none, none, none, none, none, none, some w31, none, none,
  some w650, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w9471, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w11241, some w130, some w5522, some w2805, some w4776, some w1344, some w290,
  some w353, none, none, none, some w7305, some w5800, some w2884, some w5809, some w10177, some w292, some w363, some w88,
  none, none, none, none, some w1598, some w1354, some w9256, some w12990, some w11536, some w93, none, none,
  none, none, some w201, some w82, none, some w997, some w3286, none, none, none, none, none,
  none, some w239, some w86, none, some w4814, some w1542, none, none, none, none, none, none,
  some w232, some w90, some w13092, none, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3260, none, some w7802, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2871
]
private def group30_pathWords19 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 508224447265, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 444690940210, 508224447250, 0,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562595, 444690940195, 508326068515,
  0, 662875685155, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 653927884135, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9568680001, 15729124673, 19451454241, 23211582241, 27787633441, 31764027953, 36344996641,
  40926290721, 0, 0, 0, 15659926546, 19451454226, 23211582226, 27787633426, 31770379282,
  36344996626, 40926290706, 45507564562, 0, 0, 0, 0, 23211910163, 27793183763,
  31770379283, 36345364771, 41429730323, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36345360916, 40926290708, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 41390737253, 43789879141, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40870492758, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1985258258, 0, 2554700562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586920295
]⟩

private def group30_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19550843191823, group30_pathWords19, 3, [1, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group30_pathWords19.checked 19550843191823 = true from checked_of_cells (cells := group30_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w592, some w120, some w8687, none, some w8736, some w13, none, none,
  none, none, some w591, some w119, some w8686, none, some w8735, some w12, none, none, none, some w25,
  none, none, some w921, none, some w541, none, none, none, none, none, some w77, none,
  none, none, some w428, none, none, none, none, none, none, some w66, none, none,
  some w1910, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w11731, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w10108, some w11251, some w209, some w26483, some w8491, some w1260, some w5268,
  some w80, some w7983, none, none, some w183, none, some w5525, some w8490, some w1259, some w5267, some w85, some w7982,
  none, none, none, some w10121, some w11300, some w10152, some w2020, some w957, some w1167, none, none, none,
  none, none, some w264, some w168, none, some w1584, some w2603, none, none, none, none, none,
  none, some w308, some w169, none, some w4004, some w2451, none, none, none, none, none, none,
  some w336, some w174, some w13093, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17431, none, some w10041, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2434
]
private def group30_pathWords20 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 371390563105, 444690940705, 508326069025, 0, 662875685665,
  728121033505, 0, 0, 0, 0, 371390563090, 444690940690, 508326069010, 0,
  662875685650, 728121033490, 0, 0, 0, 298089816595, 0, 0, 508224446995,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 661982054245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 653960324455, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11364959281, 14100617761, 18630613537, 23211582001, 27289731873, 32374080289, 36345365281,
  40926266145, 44400395041, 0, 0, 14049315234, 0, 23211910194, 27289731858, 32374080274,
  36345365266, 40926266130, 44400395026, 0, 0, 0, 19451453971, 23211581971, 27787633171,
  31764027939, 36344996371, 40926290451, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36345356596, 40926290484, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 41376057189, 43506763621, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40872520278, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985626913,
  0, 2557893153, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586002791
]⟩

private def group30_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19413404238375, group30_pathWords20, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group30_pathWords20.checked 19413404238375 = true from checked_of_cells (cells := group30_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, some w152, none, none, none,
  some w26, some w2, some w769, some w788, some w8684, none, some w151, some w50, none, none, none, some w25,
  some w1010, some w731, some w11688, none, some w541, some w56, none, none, none, none, some w27, none,
  some w699, none, some w550, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, some w3059, some w275, some w290,
  some w353, none, none, none, none, some w51, some w15, some w3151, some w289, some w292, some w363, some w88,
  none, none, none, some w158, some w111, some w5810, some w1158, some w957, some w1167, some w93, none, none,
  none, none, some w563, some w9234, some w3662, some w997, some w3066, none, none, none, none, none,
  none, some w675, some w86, none, none, none, none, none, none, none, none, none,
  some w725, some w90, some w4811, some w2081, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17376, none, none,
  some w14689, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165
]
private def group30_pathWords21 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 444690940210, 508292645170, 0,
  654820287250, 728121033010, 0, 0, 0, 298089816595, 371390562595, 444690940195, 508292645155,
  0, 654820286995, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 27788616481, 31768290081, 36344996641,
  40926290721, 0, 0, 0, 0, 18630613554, 23211909906, 27788616466, 31768290066,
  36344996626, 40926290706, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27788616211,
  31768289811, 36344996371, 40926290451, 45507564563, 0, 0, 0, 0, 23211909652,
  27788980756, 31768289812, 36345360916, 40926290452, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 41373948022, 43789867126, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1736811027, 0, 0, 2555683347, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270
]⟩

private def group30_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19688298922511, group30_pathWords21, 3, [2, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group30_pathWords21.checked 19688298922511 = true from checked_of_cells (cells := group30_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w592, some w120, some w4848, none, some w4427, some w13, none, none,
  none, some w2, some w591, some w119, some w4847, none, some w4426, some w12, none, none, none, some w25,
  none, none, none, none, some w541, none, none, none, none, none, some w77, none,
  some w633, none, some w428, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w812, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w14, some w18346, some w1260, some w5268,
  some w80, some w449, none, none, some w183, some w51, some w15, some w18345, some w1259, some w5267, some w85, some w204,
  none, none, none, some w158, some w111, some w5810, some w1158, some w957, some w1167, none, none, none,
  none, none, some w264, some w10154, some w2256, some w1584, some w2603, none, none, none, none, none,
  none, some w308, some w169, none, none, none, none, none, none, none, none, none,
  some w336, some w174, some w3287, some w1793, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w5209,
  none, none, some w17656, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1670
]
private def group30_pathWords22 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390563105, 444690940705, 508292645665, 0, 654820655905,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 444690940690, 508292645650, 0,
  654820655890, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  508292636980, 0, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211909921, 27788985121, 32374080289, 36345365281,
  40926266145, 45507564593, 0, 0, 14049315234, 18630613554, 23211909906, 27788985106, 32374080274,
  36345365266, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27788616211,
  31768289811, 36344996371, 40926290451, 0, 0, 0, 0, 0, 23211909684,
  27788976436, 31768289844, 36345356596, 40926290484, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41376045174, 43506751606, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1736786706,
  0, 0, 2556052242, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2585867350
]⟩

private def group30_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19688298922535, group30_pathWords22, 3, [1, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group30_pathWords22.checked 19688298922535 = true from checked_of_cells (cells := group30_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w152, none, none, none,
  some w26, some w2, some w769, some w788, some w7458, none, some w151, some w50, none, none, none, none,
  some w1010, some w731, some w8031, none, some w10444, some w56, none, none, none, none, some w27, none,
  none, none, some w550, none, none, none, none, none, none, some w31, some w944, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2965, some w130, some w342, some w14, none, some w3399, some w290,
  some w3849, none, none, none, some w1570, some w349, some w15, some w1343, some w3664, some w292, some w3848, some w88,
  none, none, none, none, some w1598, some w1354, some w9259, some w12990, some w11488, some w93, none, none,
  none, none, some w1687, some w82, some w7351, some w997, some w7939, none, none, none, none, none,
  none, some w1816, some w86, none, none, none, none, none, none, none, none, none,
  some w232, some w90, none, none, none, none, none, none, none, none, none, some w268,
  some w113, some w2452, none, none, none, none, none, none, none, none, some w1576, some w114,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3260, none, some w11152, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2871
]
private def group30_pathWords23 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 444690940210, 509115449650, 0,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562595, 444690940195, 509115449635,
  0, 654820655395, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573000513, 15729124673, 18631729953, 23211909921, 0, 32318464801, 36344996641,
  40908399393, 0, 0, 0, 15729054738, 18631729938, 23211909906, 27793183762, 32318464786,
  36344996626, 40908399378, 45507564562, 0, 0, 0, 0, 23211910163, 27793183763,
  31819715603, 36345364771, 40926290963, 45507564563, 0, 0, 0, 0, 23229772308,
  27793175060, 32318829076, 36345360916, 40908763668, 0, 0, 0, 0, 0,
  0, 28078973253, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43789866631, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1985258258, 0, 2556797714, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586920295
]⟩

private def group30_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19550893523471, group30_pathWords23, 3, [1, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group30_pathWords23.checked 19550893523471 = true from checked_of_cells (cells := group30_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w592, some w120, some w9439, none, some w4427, some w13, none, none,
  none, none, some w591, some w119, some w9438, none, some w4426, some w12, none, none, none, some w25,
  none, none, none, none, some w541, none, none, none, none, none, some w77, none,
  none, none, some w428, none, none, none, none, none, none, some w66, some w1557, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1716, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1844, some w2116, some w209, some w7860, some w8501, some w1260, some w5268,
  some w80, some w1334, none, none, some w183, none, some w7316, some w8500, some w1259, some w5267, some w85, some w1358,
  none, none, none, some w1431, some w111, none, some w7350, some w957, some w7396, none, none, none,
  none, none, some w1968, some w168, some w9267, some w1584, some w10267, none, none, none, none, none,
  none, some w2332, some w169, none, none, none, none, none, none, none, none, none,
  some w336, some w174, none, none, none, none, none, none, none, none, none, some w385,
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
private def group30_pathWords24 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 371390563105, 444690940705, 509115450145, 0, 654820655905,
  728121033505, 0, 0, 0, 0, 371390563090, 444690940690, 509115450130, 0,
  654820655890, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 509115241285, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982041735, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434087473, 14049384993, 18630613537, 23229776673, 28079112993, 32374080289, 36345365281,
  40926266145, 45506446113, 0, 0, 14049315234, 0, 23229776658, 28079112978, 32374080274,
  36345365266, 40926266130, 45506446098, 0, 0, 0, 18631729683, 23211909651, 0,
  32318464531, 36344996371, 40908399123, 0, 0, 0, 0, 0, 23229767988,
  27793170740, 32318824756, 36345356596, 40908759348, 0, 0, 0, 0, 0,
  0, 28078904133, 32373871429, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 0, 0, 0,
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

private def group30_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19413454570023, group30_pathWords24, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group30_pathWords24.checked 19413454570023 = true from checked_of_cells (cells := group30_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w152, none, none, none,
  some w26, some w2, some w769, some w788, none, some w5078, some w151, some w50, none, none, none, some w30262,
  some w1010, some w731, none, some w5077, some w10444, some w56, none, none, none, none, some w27, some w8676,
  none, none, some w550, some w461, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w12746, some w130, some w139, some w14, none, none, some w290,
  some w353, none, none, none, some w7844, some w26316, some w15, some w1343, some w1920, some w292, some w363, some w88,
  none, none, none, some w26317, some w1598, some w1354, some w2169, some w8536, some w11488, some w93, none, none,
  none, none, some w201, some w82, some w15106, some w997, some w3286, some w1746, none, none, none, none,
  none, some w239, some w86, none, none, some w1203, none, none, none, none, none, none,
  some w232, some w90, none, none, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2799, none, none,
  none, none, none, some w9168, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7821
]
private def group30_pathWords25 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 444690940210, 0, 581519970610,
  654820287250, 728121033010, 0, 0, 0, 319278321955, 371390562595, 444690940195, 0,
  581519970595, 654820655395, 728121032995, 0, 0, 0, 0, 371390558740, 444681304660,
  0, 0, 654820651540, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9568680081, 15729124673, 18630613553, 23211909921, 0, 0, 36344996641,
  40926290721, 0, 0, 0, 15659927826, 19954895122, 23211909906, 27793183762, 32374079794,
  36344996626, 40926290706, 45507564562, 0, 0, 0, 19954895123, 23211910163, 27793183763,
  32374079779, 36344998163, 40926290963, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32364444244, 36345360916, 40926290708, 43781748308, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164413202, 0, 0,
  0, 0, 0, 2775025938, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2775025940
]⟩

private def group30_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19551094850063, group30_pathWords25, 3, [1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group30_pathWords25.checked 19551094850063 = true from checked_of_cells (cells := group30_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, some w2004, none, none, some w152, none, none, none,
  some w26, some w2, some w769, some w2003, none, some w6202, some w151, some w50, none, none, none, some w25,
  some w1010, some w5326, none, some w8696, some w541, some w56, none, none, none, none, some w27, some w3558,
  none, some w689, some w550, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, some w2748, some w4349, some w290,
  some w353, none, none, none, none, some w51, some w15, some w2807, some w4348, some w292, some w363, some w88,
  none, none, none, some w158, some w111, some w7875, some w7890, some w957, some w1167, some w93, none, none,
  none, none, some w563, some w82, some w6920, some w997, some w3066, none, none, none, none, none,
  none, some w675, some w86, none, none, none, none, none, none, none, none, none,
  some w725, some w90, none, some w5574, none, none, none, none, none, none, none, some w781,
  some w113, some w2172, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2063, none, none, none, some w17553,
  none, none, none, none, none, none, none, none, none, some w14654
]
private def group30_pathWords26 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 444685656865, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 444685656850, 0, 581525193010,
  654820287250, 728121033010, 0, 0, 0, 298089816595, 371390562595, 444685656595, 0,
  581525192995, 654820286995, 728121032995, 0, 0, 0, 0, 371390558740, 444686021140,
  0, 581525189140, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 27792876321, 32368796449, 36344996641,
  40926290721, 0, 0, 0, 0, 18630613554, 23211909906, 27792876306, 32368796434,
  36344996626, 40926290706, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27792876051,
  32368796179, 36344996371, 40926290451, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32369160724, 36345360916, 40926290452, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 43507882102, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43789867399, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413347, 0,
  0, 0, 2304025107, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2304389652
]⟩

private def group30_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19692560335375, group30_pathWords26, 3, [2, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group30_pathWords26.checked 19692560335375 = true from checked_of_cells (cells := group30_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w592, some w120, none, some w6204, some w4427, some w13, none, none,
  none, some w2, some w591, some w119, none, some w6203, some w4426, some w12, none, none, none, some w25,
  none, some w5326, none, none, some w541, none, none, none, none, none, some w77, some w5888,
  none, some w1092, some w428, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, some w1304,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w14, some w1025, some w1260, some w5268,
  some w80, some w449, none, none, some w183, some w51, some w15, some w1043, some w1259, some w5267, some w85, some w204,
  none, none, none, some w158, some w111, some w7875, some w7890, some w957, some w1167, none, none, none,
  none, none, some w264, some w168, some w11377, some w1584, some w2603, none, none, none, none, none,
  none, some w308, some w169, none, none, none, none, none, none, none, none, none,
  some w336, some w174, none, some w3169, none, none, none, none, none, none, none, some w385,
  some w167, some w2450, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w5205, none, none,
  none, some w1021, some w3810, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w24410, some w10042, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1868
]
private def group30_pathWords27 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390563105, 444690940705, 0, 581525193505, 654820655905,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 444690940690, 0, 581525193490,
  654820655890, 728121033490, 0, 0, 0, 298089816595, 0, 444685656595, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 444686016820,
  0, 581525184820, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 696108030070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211909921, 27792851745, 32374080289, 36345365281,
  40926266145, 45507564593, 0, 0, 14049315234, 18630613554, 23211909906, 27792851730, 32374080274,
  36345365266, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27792876051,
  32368796179, 36344996371, 40926290451, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32369156404, 36345356596, 40926290484, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 43541436534, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43506751879, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164413346, 0, 0,
  0, 2271560466, 2557891634, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2304385332, 2557893172, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587121272
]⟩

private def group30_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19692560335399, group30_pathWords27, 3, [1, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group30_pathWords27.checked 19692560335399 = true from checked_of_cells (cells := group30_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w592, some w120, some w15603, some w358, some w4427, some w13, none, none,
  none, none, some w591, some w119, some w15602, some w357, some w4426, some w12, none, none, none, some w25,
  none, none, some w4641, none, some w541, none, none, none, none, none, some w77, none,
  some w1509, none, some w428, none, none, none, none, none, none, some w66, none, some w416,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w1282, some w1142, some w902, some w5268,
  some w80, some w449, none, none, some w183, none, some w5525, some w1128, some w917, some w5267, some w85, some w204,
  none, none, none, some w158, some w111, none, some w7892, some w957, some w1167, none, none, none,
  none, none, some w264, some w168, some w12943, some w1584, some w2603, none, none, none, none, none,
  none, some w308, some w1480, some w2755, none, none, none, none, none, none, none, none,
  some w336, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, some w2763, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9969,
  none, none, some w17431, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w11104
]
private def group30_pathWords28 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 371390563105, 444690940705, 517918573345, 581593023265, 654820655905,
  728121033505, 0, 0, 0, 0, 371390563090, 444690940690, 517918573330, 581593023250,
  654820655890, 728121033490, 0, 0, 0, 298089816595, 0, 0, 517918204435,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  517918564660, 0, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 581592814405, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211909681, 27793179425, 32369885985, 36345365281,
  40926266145, 45507564593, 0, 0, 14049315234, 0, 23211910194, 27793179410, 32369885970,
  36345365266, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  32369910291, 36344996371, 40926290451, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32369910324, 36345356596, 40926290484, 0, 0, 0, 0, 0,
  0, 27793171269, 31837000517, 36349551429, 0, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43541424519, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550705, 0, 0, 1985626913,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1985618228
]⟩

private def group30_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19421977395751, group30_pathWords28, 3, [0, 3, 6]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group30_pathWords28.checked 19421977395751 = true from checked_of_cells (cells := group30_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w2093, some w152, none, none, none,
  some w26, some w2, some w769, some w788, none, some w2092, some w151, some w50, none, none, none, none,
  some w1010, some w731, none, some w31574, some w10444, some w56, none, none, none, none, some w27, none,
  none, some w7468, some w550, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3384, some w130, some w369, some w14, none, none, some w290,
  some w3674, none, none, none, some w1740, some w377, some w15, some w1343, some w1920, some w292, some w3673, some w88,
  none, none, none, none, some w1598, some w1354, some w2169, some w28018, some w11488, some w93, none, none,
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
private def group30_pathWords29 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 590395777825, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 444690940210, 0, 590395777810,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562595, 444690940195, 0,
  590396145955, 654820655395, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 590396142100, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9572934977, 15729124673, 18630681377, 23211909921, 0, 0, 36344996641,
  40639963937, 0, 0, 0, 15728006162, 18630681362, 23211909906, 27793183762, 32374079794,
  36344996626, 40639963922, 45507564562, 0, 0, 0, 0, 23211910163, 27793183763,
  32374079779, 36899759123, 40926290963, 45507564563, 0, 0, 0, 0, 23212995092,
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

private def group30_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19568006283791, group30_pathWords29, 3, [1, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group30_pathWords29.checked 19568006283791 = true from checked_of_cells (cells := group30_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w15506, none, some w3, some w823, none, some w713, none, none, some w13, none, none,
  none, some w2, none, some w1491, some w712, none, some w15670, some w12, none, none, none, some w1360,
  none, none, some w31172, none, none, some w9509, none, none, none, none, some w15520, some w344,
  some w15610, none, some w4035, some w1781, none, none, none, none, none, none, some w8693, none,
  none, some w154, none, none, none, none, none, none, some w5335, none, none, none,
  none, none, none, none, none, none, none, some w5344, none, none, none, none,
  none, none, none, none, none, none, some w5360, none, none, none, none, none,
  none, none, none, none, none, some w5370, none, none, none, none, none, none,
  none, none, none, none, none, some w971, none, some w1501, some w14, some w6459, some w5822, some w1287,
  some w80, some w449, none, none, some w436, some w51, some w15, none, some w4351, some w1314, some w85, some w1132,
  none, none, none, none, some w2073, none, some w11392, some w28174, some w15300, some w1251, none, none,
  none, none, none, some w11334, some w11389, some w15244, some w3545, some w1196, none, none, none, none,
  none, some w400, some w15127, some w15242, some w4808, some w2304, none, none, none, none, none, none,
  some w479, some w11447, none, none, none, none, none, none, none, none, none, some w662,
  some w11522, none, none, none, none, none, none, none, none, none, some w711, some w10329,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17248, none, none,
  none, none, some w3812, some w1641, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w3380, some w2875,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group30_pathWords30 : PathTable 10 := ⟨#[
  0, 165232129105, 0, 298089816865, 361760323105, 0, 517986403105, 0, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 444690810130, 517986403090, 0,
  654825440530, 728121033490, 0, 0, 0, 296661518755, 0, 0, 517986194755,
  0, 0, 728120825155, 0, 0, 0, 0, 348537788980, 444690800980,
  517986390580, 0, 654825431380, 728121020980, 0, 0, 0, 0, 0,
  0, 517986194245, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517983195430, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591149732455, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662302697080, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701238503305,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 0, 18162939425, 23211909921, 27793175633, 32374150193, 36950065953,
  40926266145, 45507564593, 0, 0, 15729124626, 18630613554, 23211909906, 0, 32373949714,
  36950065938, 40926266130, 45507563826, 0, 0, 0, 0, 21783611811, 0,
  32374149411, 36949857603, 40926057795, 45507563811, 0, 0, 0, 0, 0,
  27793174868, 32374137140, 36950053428, 40926253620, 45507551540, 0, 0, 0, 0,
  0, 27793175061, 32374137621, 36949857093, 40926589461, 45507552021, 0, 0, 0,
  0, 0, 0, 32373940566, 36946858278, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41393918567, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43827406456,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1135183714, 0, 0,
  0, 0, 2590327570, 2844222738, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557878580, 2844222004, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group30_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582230631, group30_pathWords30, 3, [1, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group30_pathWords30.checked 20100582230631 = true from checked_of_cells (cells := group30_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w100, some w713, none, some w2224, some w13, none, none,
  none, some w2, none, none, some w712, none, none, some w12, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  some w1985, none, none, some w67, none, none, none, none, none, some w4, some w8693, none,
  some w263, some w154, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1501, some w14, some w448, some w2293, some w1287,
  some w80, some w141, none, none, some w17, some w51, some w15, some w373, some w2292, some w1314, some w85, some w142,
  none, none, none, none, some w319, none, some w1271, some w512, some w16, some w92, none, none,
  none, none, some w73, some w22, some w5009, some w3407, some w162, some w365, none, none, none, none,
  none, some w87, some w9279, some w618, some w1240, some w919, none, none, none, none, none, none,
  some w1283, some w23, none, none, none, none, none, none, none, none, none, some w1468,
  some w35, none, none, none, none, none, none, none, none, none, some w1711, some w37,
  none, none, none, none, none, none, none, none, none, some w1874, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1410, none, none, none, some w2283, some w1815, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w8430, some w3520, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group30_pathWords31 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690813985, 517986403105, 0, 654825444385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 517986403090, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517986398500, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 517986194245, 0, 654825427525, 728120824645, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18162939425, 23211909921, 27793175585, 32374149921, 36950065953,
  40926266145, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32374149906,
  36950065938, 40926266130, 45507564306, 0, 0, 0, 0, 22588918179, 0,
  32374150179, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32374149924, 36950061348, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32374137141, 36350136901, 40926589509, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41394906744, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843217289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450744369, 0, 0,
  0, 2590327585, 2844222001, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557878581, 2844222005, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group30_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582230839, group30_pathWords31, 3, [0, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group30_pathWords31.checked 20100582230839 = true from checked_of_cells (cells := group30_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, some w390, none, some w2224, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, some w109,
  some w1985, none, some w1801, some w67, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w1310, some w14, some w1972, some w2293, some w4356,
  some w28609, some w141, none, none, some w17, some w51, some w15, some w373, some w2292, none, some w5844, some w142,
  none, none, none, some w1994, some w319, none, some w3280, some w512, some w16, some w176, none, none,
  none, none, some w73, some w22, some w5009, some w3407, some w162, some w365, none, none, none, none,
  none, some w146, some w9279, some w618, some w2215, some w919, none, none, none, none, none, none,
  some w1283, some w23, none, none, none, none, none, none, none, none, none, some w1468,
  some w35, none, none, none, none, none, none, none, none, none, some w1711, some w37,
  none, none, none, none, none, none, none, none, none, some w1874, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w772, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group30_pathWords32 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 517986402865, 0, 654825444385,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517986398500, 0, 654825427540, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 17825307185, 23211909921, 27793175841, 32374149921, 36350153761,
  40926590241, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32374149906,
  0, 40926590274, 45507564306, 0, 0, 0, 18562386339, 22588918179, 0,
  32374149651, 36950065683, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32374149924, 36950061348, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793174821, 32374137141, 36350136901, 40926589221, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41394906744, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843217289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2557891361, 2844222753, 0, 0, 0, 0, 0, 0,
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

private def group30_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582230935, group30_pathWords32, 3, [0, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group30_pathWords32.checked 20100582230935 = true from checked_of_cells (cells := group30_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, some w100, some w390, none, some w2224, some w11, none, none,
  none, some w2, none, none, some w31171, none, none, some w7025, none, none, none, none,
  some w1252, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  some w1985, none, none, some w67, none, none, none, none, none, some w4, some w11701, none,
  some w263, some w1177, none, none, none, none, none, none, some w6556, none, none, none,
  none, none, none, none, none, none, none, some w7473, none, none, none, none,
  none, none, none, none, none, none, some w7496, none, none, none, none, none,
  none, none, none, none, none, some w7501, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, none, some w2293, some w4356,
  some w79, some w141, none, none, some w17, some w51, some w15, some w373, some w2292, some w28173, some w10274, some w142,
  none, none, none, some w2741, none, none, some w1271, some w512, some w16, some w92, none, none,
  none, none, some w73, some w22, some w12952, some w3407, some w162, some w1506, none, none, none, none,
  none, some w87, some w27420, some w618, some w1709, some w4186, none, none, none, none, none, none,
  some w96, some w9319, none, none, none, none, none, none, none, none, none, some w115,
  some w10297, none, none, none, none, none, none, none, none, none, some w140, some w10332,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1410, none, none, none, some w772, some w2437, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w11156, some w7302, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2486
]
private def group30_pathWords33 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 444690813985, 517986402865, 0, 654825444385,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517986137410, 0,
  0, 728120767810, 0, 0, 0, 0, 361337686435, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517986398500, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 517986136645, 0, 654825427525, 728120767045, 0, 0, 0, 0,
  0, 0, 517983257110, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591150719335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662318487160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701491144585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 0, 32374149921, 36350153761,
  40926265905, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32374149906,
  36949800258, 40926000450, 45507564306, 0, 0, 0, 17740302755, 0, 0,
  32374150179, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32374133540, 36950061348, 40926261540, 45507547940, 0, 0, 0, 0,
  0, 27793175109, 32374133301, 36350136901, 40925999685, 45507547701, 0, 0, 0,
  0, 0, 0, 32373941334, 36946919958, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41394905447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43843196536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450744369, 0, 0,
  0, 2557891361, 2844222769, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557874741, 2844221749, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736875401
]⟩

private def group30_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582229783, group30_pathWords33, 3, [0, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group30_pathWords33.checked 20100582229783 = true from checked_of_cells (cells := group30_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w100, some w11702, none, some w2224, some w542, none, none,
  some w26, some w2, some w285, some w477, some w31176, none, some w9476, some w2472, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w27, none,
  some w7465, none, none, some w397, none, none, none, none, none, some w31, some w8043, none,
  some w834, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w1249, some w2293, some w15243,
  some w1448, some w141, none, none, some w17, some w51, some w15, some w1035, some w2292, some w28178, some w3410, some w142,
  none, none, none, none, none, none, some w1446, some w512, some w16, some w93, none, none,
  none, none, some w201, some w82, some w8526, some w13054, some w684, some w546, none, none, none, none,
  none, some w239, some w86, some w8560, some w564, some w1274, none, none, none, none, none, none,
  some w232, some w90, none, none, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, none,
  none, none, some w1615, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w11170
]
private def group30_pathWords34 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690813985, 517986276385, 0, 654825444385,
  728120906785, 0, 0, 251665994770, 298089816850, 371390558530, 444690813970, 517986276370, 0,
  654825444370, 728120906770, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  517986398740, 0, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 517986263365, 0, 654825431365, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27793175105, 32374149921, 36949939233,
  40926139425, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793174850, 32374149906,
  36949939218, 40926139410, 45507564306, 0, 0, 0, 0, 0, 0,
  32374150163, 36950065683, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32374141460, 36950061588, 40926261780, 45507555860, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36949926213, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 0,
  0, 0, 2557891346, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2590187845
]⟩

private def group30_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582232863, group30_pathWords34, 3, [1, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group30_pathWords34.checked 20100582232863 = true from checked_of_cells (cells := group30_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w100, some w713, none, some w2224, some w13, none, none,
  none, some w2, none, none, some w712, none, none, some w12, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  some w1985, none, none, some w67, none, none, none, none, none, some w4, some w1456, none,
  some w263, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w448, some w2293, some w1287,
  some w80, some w141, none, none, some w17, some w51, some w15, some w373, some w2292, some w1314, some w85, some w142,
  none, none, none, none, none, none, some w1271, some w512, some w16, some w92, none, none,
  none, none, some w73, some w22, some w2022, some w3407, some w162, some w165, none, none, none, none,
  none, some w87, some w21, some w2447, some w160, some w475, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1410, none, none, none, some w2283, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4975, some w4131, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group30_pathWords35 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690813985, 517986403105, 0, 654825444385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 517986403090, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517986398500, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 517986259525, 0, 654825427525, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27793175585, 32374149921, 36950065953,
  40926266145, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32374149906,
  36950065938, 40926266130, 45507564306, 0, 0, 0, 0, 0, 0,
  32374150179, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32374141220, 36950061348, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36949922373, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450744369, 0, 0,
  0, 2590327585, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2590184005, 2844222277, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group30_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582232887, group30_pathWords35, 3, [0, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group30_pathWords35.checked 20100582232887 = true from checked_of_cells (cells := group30_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w11702, none, some w2224, some w542, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, some w109,
  some w1985, none, some w1801, some w67, none, none, none, none, none, some w4, some w1456, none,
  some w263, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w1972, some w2293, some w15243,
  some w1448, some w141, none, none, some w17, some w51, some w15, some w373, some w2292, none, some w5844, some w142,
  none, none, none, some w522, none, none, some w3280, some w512, some w16, some w176, none, none,
  none, none, some w73, some w22, some w2022, some w3407, some w162, some w165, none, none, none, none,
  none, some w146, some w7896, some w2447, some w2215, some w897, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w10052, some w1051,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2284
]
private def group30_pathWords36 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 517986276385, 0, 654825444385,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517986398500, 0, 654825427540, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 517986259525, 0, 654825427525, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27793175841, 32374149921, 36949939233,
  40926139425, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32374149906,
  0, 40926590274, 45507564306, 0, 0, 0, 17807411619, 0, 0,
  32374149651, 36950065683, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32374141220, 36950061348, 40926261540, 45507555620, 0, 0, 0, 0,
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
  0, 0, 0, 0, 2590322980, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737137545
]⟩

private def group30_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582232983, group30_pathWords36, 3, [3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group30_pathWords36.checked 20100582232983 = true from checked_of_cells (cells := group30_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, some w59, none, some w9475, some w11, none, none,
  none, some w2, none, some w661, some w19600, none, some w7486, some w2929, none, none, none, some w1026,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, some w344,
  some w2910, none, some w4035, some w667, none, none, none, none, none, some w4, some w1456, none,
  some w263, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w971, none, some w139, some w14, none, some w749, some w188,
  some w79, some w41, none, none, some w436, some w51, some w15, none, some w3836, some w18756, some w7943, some w1132,
  none, none, none, none, none, none, some w11392, some w512, some w16, some w1251, none, none,
  none, none, some w73, some w22, some w2022, some w6933, some w639, some w165, none, none, none, none,
  none, some w400, some w18514, some w2447, some w4808, some w2766, none, none, none, none, none, none,
  some w479, some w23, none, none, none, none, none, none, none, none, none, some w662,
  some w35, none, none, none, none, none, none, none, none, none, some w711, some w37,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1442, some w1051,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w3961
]
private def group30_pathWords37 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 517983327265, 0, 654825432145,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 517986260290, 0,
  654825428290, 728120890690, 0, 0, 0, 283826948515, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  517983326500, 0, 654825431380, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 517986259525, 0, 654825427525, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 0, 18630613553, 23211909921, 0, 32374150177, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 0, 32373957906,
  36949923138, 40926123330, 45507563826, 0, 0, 0, 0, 0, 0,
  32374149411, 36950065683, 40926265875, 45507563811, 0, 0, 0, 0, 23211909924,
  27793174820, 32374141220, 36946989348, 40926589220, 45507555620, 0, 0, 0, 0,
  0, 27793175061, 32374141461, 36949922373, 40926589461, 45507555861, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557882660, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736088969
]⟩

private def group30_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582232663, group30_pathWords37, 3, [3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group30_pathWords37.checked 20100582232663 = true from checked_of_cells (cells := group30_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, some w11702, none, some w2224, some w542, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  some w1985, none, none, some w67, none, none, none, none, none, some w4, some w1456, none,
  some w263, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1310, some w14, none, some w2293, some w15243,
  some w1448, some w141, none, none, some w17, some w51, some w15, some w373, some w2292, none, some w5844, some w142,
  none, none, none, none, some w319, none, some w1271, some w512, some w16, some w92, none, none,
  none, none, some w73, some w22, some w2022, some w3407, some w162, some w165, none, none, none, none,
  none, some w87, some w9279, some w2447, some w160, some w919, none, none, none, none, none, none,
  some w1283, some w23, none, none, none, none, none, none, none, none, none, some w1468,
  some w35, none, none, none, none, none, none, none, none, none, some w1711, some w37,
  none, none, none, none, none, none, none, none, none, some w1874, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1410, none, none, none, some w772, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w8430, some w3520, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group30_pathWords38 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 517986276385, 0, 654825444385,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517986398500, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 517986259525, 0, 654825427525, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 17825307185, 23211909921, 0, 32374149921, 36949939233,
  40926139425, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32374149906,
  0, 40926590274, 45507564306, 0, 0, 0, 0, 22588918179, 0,
  32374150179, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32374141220, 36950061348, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32374137141, 36949922373, 40926122565, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41394906744, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843217289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450744369, 0, 0,
  0, 2557891361, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557878581, 2844222005, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group30_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582234903, group30_pathWords38, 3, [0, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group30_pathWords38.checked 20100582234903 = true from checked_of_cells (cells := group30_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w1452, some w1, some w3, some w137, none, some w59, none, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, some w109,
  some w8042, none, some w1801, some w801, none, none, none, none, none, some w4, some w1456, none,
  some w263, some w18, none, none, none, none, none, none, some w1454, none, none, none,
  none, none, none, none, none, none, none, some w1529, none, none, none, none,
  none, none, none, none, none, none, some w1512, none, none, none, none, none,
  none, none, none, none, none, some w1532, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, none, some w749, some w188,
  some w79, some w41, none, none, some w17, some w359, some w15, none, some w254, none, none, none,
  none, none, none, some w522, some w5241, none, some w4155, some w512, some w16, some w445, none, none,
  none, none, some w73, some w22, some w2022, some w10248, some w639, some w165, none, none, none, none,
  none, some w146, some w7896, some w2447, some w2215, some w897, none, none, none, none, none, none,
  some w321, some w2759, none, none, none, none, none, none, none, none, none, some w376,
  some w2896, none, none, none, none, none, none, none, none, none, some w509, some w3292,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1410, none, some w6057, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2282
]
private def group30_pathWords39 : PathTable 10 := ⟨#[
  0, 160096098865, 251665994785, 298089816865, 362514326305, 0, 517983327265, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517986259540, 0, 654825427540, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 517986259525, 0, 654825427525, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146407015, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249490040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700387190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 0, 32374150177, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 32373957954,
  0, 0, 0, 0, 0, 0, 17807411619, 22085601699, 0,
  32374145555, 36950065683, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 32374141220, 36949922388, 40926589220, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32374141221, 36949922373, 40926589221, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650438, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390593127, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774199416,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450744369, 0, 2023383841,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371045
]⟩

private def group30_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582240919, group30_pathWords39, 3, [0, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group30_pathWords39.checked 20100582240919 = true from checked_of_cells (cells := group30_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w390, some w19711, some w2224, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w2155,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, some w19517,
  some w1985, some w19710, some w3438, some w67, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w18002, some w18039, some w1443, some w14, some w1688, some w2293, some w4356,
  some w79, some w141, none, none, some w17, some w51, some w15, some w373, some w2292, none, some w5844, some w142,
  none, none, none, some w6890, some w3653, some w18393, some w1271, some w512, some w16, some w92, none, none,
  none, none, some w73, some w22, some w5009, some w3407, some w162, some w365, none, none, none, none,
  none, some w18392, some w21, some w18764, some w1240, none, none, none, none, none, none, none,
  some w96, some w23, some w18876, some w1195, none, none, none, none, none, none, none, some w18762,
  some w35, none, none, none, none, none, none, none, none, none, some w19007, some w37,
  none, none, none, none, none, none, none, none, none, some w19163, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w23526,
  none, none, none, none, none, some w25348, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w17848
]
private def group30_pathWords40 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 517986402865, 591203026225, 654825444385,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298141118995, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 457824146260,
  517986398500, 591203013460, 654748919380, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10613318961, 14338852641, 18583488289, 23211909921, 27173422881, 32374149921, 36350153761,
  40926265905, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32374149906,
  0, 40926590274, 45507564306, 0, 0, 0, 18633819939, 23263212051, 28614009939,
  32374150179, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32374149924, 36950061348, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 28614009141, 32373936709, 36950188341, 40926589509, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922010534, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36950061351, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41445167736, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44647393161, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1161455393, 0, 0, 0,
  0, 0, 2792506673, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2792493908
]⟩

private def group30_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582294295, group30_pathWords40, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group30_pathWords40.checked 20100582294295 = true from checked_of_cells (cells := group30_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w182, some w390, none, some w3880, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w2155,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, some w97, some w1801, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w3968, some w14, some w2493, some w749, some w1523,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, none, none, none,
  none, none, none, some w6890, some w3653, some w277, some w3280, some w512, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w6132, some w639, none, none, none, none, none,
  none, some w146, some w21, some w618, some w2215, none, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2655, some w23520,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w23521
]
private def group30_pathWords41 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 517986402865, 0, 654752180785,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298141118995, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 591146415700, 654825427540, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18633819937, 23211909921, 27153439281, 32374150177, 36950065713,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18633819939, 23263212051, 27181681059,
  32374149651, 36950065683, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36350136916, 40926589220, 0, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36350136901, 40926589221, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983070241, 1160210993, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1160219043
]⟩

private def group30_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582296215, group30_pathWords41, 3, [0, 2, 3]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group30_pathWords41.checked 20100582296215 = true from checked_of_cells (cells := group30_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w1452, some w1, some w3, some w137, some w182, some w390, none, some w31902, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, some w2155,
  some w11643, none, some w205, none, none, some w0, none, none, none, none, some w7, some w109,
  some w1699, some w97, some w1801, none, none, none, none, none, none, some w4, some w211, some w1176,
  some w263, none, none, none, none, none, none, none, some w1454, none, none, none,
  none, none, none, none, none, none, none, some w1529, none, none, none, none,
  none, none, none, none, none, none, some w1512, none, none, none, none, none,
  none, none, none, none, none, some w1532, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w340, some w14, some w4144, some w749, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w73, some w22, some w352, none, none, none, none, none, none, none,
  none, some w146, some w21, none, none, none, none, none, none, none, none, none,
  some w321, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w14497,
  some w8389, some w149, some w14608, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6841, some w472, some w515, none, none, none,
  none, none, none, none, none, some w1787, some w2282, none, none, none, none, none,
  none, none, none, none, some w4968
]
private def group30_pathWords42 : PathTable 10 := ⟨#[
  0, 160096098865, 251665994785, 298089816865, 362514326305, 434906896945, 517986402865, 0, 654753163825,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 298141118995, 362565628435, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987620, 591146415700, 654825427540, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146415685, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146407015, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249490040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700387190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18916942625, 23211909921, 26885003825, 32374150177, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 0, 0, 0, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936710, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1185515297, 1453950753, 1737073441, 2023384097,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1453950756, 1737073444, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073445, 2023371045, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371334
]⟩

private def group30_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582302359, group30_pathWords42, 2, [0, 3, 4, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group30_pathWords42.checked 20100582302359 = true from checked_of_cells (cells := group30_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w182, some w390, none, some w3880, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, some w2155,
  some w11643, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w97, some w3438, none, none, none, none, none, none, some w4, some w1244, some w1176,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w599, some w340, some w14, none, some w749, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w14938, some w3653, none, some w4155, none, none, none, none, none,
  none, none, some w73, none, some w582, none, none, none, none, none, none, none,
  none, none, some w21, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2655, some w14497,
  some w8389, none, some w14608, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w23581, some w23759, none, some w12557, none,
  none, none, none, none, none, none, some w6841, none, some w515, none, none, none,
  none, none, none, none, none, none, some w2066
]
private def group30_pathWords43 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 434906896945, 517986402865, 0, 654752180785,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 298141118995, 362565628435, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 654748919380, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987845, 591146415685, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124385, 18916942625, 23211909921, 0, 32374150177, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 18968244755, 23263212051, 0,
  32374145555, 0, 0, 0, 0, 0, 0, 0, 23211909924,
  0, 32373941844, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983070241, 1185515297, 1453950753, 0, 2023384097,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1185515299, 1453950755,
  0, 2023383571, 0, 0, 0, 0, 0, 0, 0,
  1453950756, 0, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990398533
]⟩

private def group30_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582304279, group30_pathWords43, 2, [0, 2, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group30_pathWords43.checked 20100582304279 = true from checked_of_cells (cells := group30_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w390, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, none, some w1801, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w7849, some w14, some w483, some w749, some w1523,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, none, none, none,
  none, none, none, some w3144, some w319, none, some w3280, some w512, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w6132, some w639, some w326, none, none, none, none,
  none, some w146, some w21, some w618, some w2215, none, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7251,
  none, none, some w24157, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515
]
private def group30_pathWords44 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517986402865, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 0, 654825427540, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18633818673, 23211909921, 27181750833, 32374150177, 36950065713,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18633818643, 22588918179, 0,
  32374149651, 36950065683, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36350136916, 40926589220, 43774408276, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36350136901, 40926589221, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164613665, 0, 0, 2023384353,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044
]⟩

private def group30_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100586424983, group30_pathWords44, 3, [0, 3, 6]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group30_pathWords44.checked 20100586424983 = true from checked_of_cells (cells := group30_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, some w109,
  some w8042, none, some w1801, some w801, none, none, none, none, none, some w4, some w1456, none,
  some w263, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w1519, some w14, some w483, some w749, some w188,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w254, none, none, none,
  none, none, none, some w3144, none, none, some w3280, some w512, some w16, some w176, none, none,
  none, none, some w73, some w22, some w2022, some w10248, some w639, some w165, none, none, none, none,
  none, some w146, some w7896, some w2447, some w2215, some w897, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7251,
  none, none, some w6057, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515
]
private def group30_pathWords45 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517986259540, 0, 654825427540, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 517986259525, 0, 654825427525, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18626549793, 23211909921, 27181750833, 32374150177, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  0, 0, 0, 0, 0, 0, 18633818643, 0, 0,
  32374149651, 36950065683, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32374141220, 36949922388, 40926589220, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32374141221, 36949922373, 40926589221, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164613665, 0, 0, 2023383841,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044
]⟩

private def group30_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100586427031, group30_pathWords45, 3, [0, 3, 6]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group30_pathWords45.checked 20100586427031 = true from checked_of_cells (cells := group30_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w59, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, some w62, none, none, none, none, none, none, some w4, some w1456, none,
  some w263, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1519, some w14, some w483, some w749, some w188,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w254, none, none, none,
  none, none, none, some w3144, some w319, none, some w1271, some w512, some w16, some w92, none, none,
  none, none, some w73, some w22, some w2022, some w266, some w639, some w165, none, none, none, none,
  none, some w87, some w21, some w2447, some w160, some w475, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7251,
  some w5768, none, some w6057, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w5483, none, some w515, none, none, none,
  none, none, none, none, none, none, some w2066
]
private def group30_pathWords46 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983327265, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 517986259525, 0, 654825427525, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18626549793, 23211909921, 27181750833, 32374150177, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  0, 0, 0, 0, 0, 0, 18633818643, 22588918179, 0,
  32374150179, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32374141220, 36946650708, 40926589220, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36949922373, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164613665, 1446680609, 0, 2023383841,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1446680612, 0, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990398533
]⟩

private def group30_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100586428951, group30_pathWords46, 3, [0, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group30_pathWords46.checked 20100586428951 = true from checked_of_cells (cells := group30_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w59, none, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, none, none, none, none, none, none, some w4, some w1456, none,
  some w263, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w483, some w749, some w188,
  some w79, some w41, none, none, some w17, some w359, some w15, none, some w254, none, none, none,
  none, none, none, some w3144, some w14960, none, some w4155, some w512, some w16, some w445, none, none,
  none, none, some w73, some w22, some w2022, none, some w639, some w165, none, none, none, none,
  none, some w87, some w21, some w2447, some w160, some w475, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5768, none, some w6057, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2066
]
private def group30_pathWords47 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983327265, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 517986259525, 0, 654825427525, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27181750833, 32374150177, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 32373957954,
  0, 0, 0, 0, 0, 0, 18633818643, 22660350483, 0,
  32374145555, 36950065683, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 32374141220, 0, 40926589220, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36949922373, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1446680609, 0, 2023383841,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990398533
]⟩

private def group30_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100586435095, group30_pathWords47, 3, [0, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group30_pathWords47.checked 20100586435095 = true from checked_of_cells (cells := group30_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, some w390, none, some w3880, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w2155,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w97, some w1801, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w3968, some w14, some w483, some w749, some w1523,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, none, none, none,
  none, none, none, some w3144, some w3653, some w277, some w3280, some w512, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w6132, some w639, some w326, none, none, none, none,
  none, some w146, some w21, some w618, some w2215, none, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7251,
  none, none, none, none, some w1759, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4123
]
private def group30_pathWords48 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 517986402865, 0, 654752180785,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298141118995, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146415700, 654825427540, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18633819937, 23211909921, 27181750833, 32374150177, 36950065713,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18633818643, 23263212051, 27181681059,
  32374149651, 36950065683, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36350136916, 40926589220, 43774408276, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36350136901, 40926589221, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164613665, 0, 0, 0,
  0, 2557911841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557911844
]⟩

private def group30_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100586488471, group30_pathWords48, 3, [0, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group30_pathWords48.checked 20100586488471 = true from checked_of_cells (cells := group30_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w182, some w390, none, some w3880, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w2155,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w97, some w62, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3968, some w14, some w483, some w749, some w1523,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, none, none, none,
  none, none, none, some w3144, some w3653, some w277, some w1271, some w512, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w266, some w639, some w326, none, none, none, none,
  none, some w87, some w21, some w618, some w1240, none, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7251,
  some w8389, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6841
]
private def group30_pathWords49 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 517986402865, 0, 654752180785,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298141118995, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18633819937, 23211909921, 27181750833, 32374150177, 36950065713,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18633818643, 23263212051, 27181681059,
  32374150179, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 40926589220, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40926589509, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164613665, 1453950753, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1453950756
]⟩

private def group30_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100586490391, group30_pathWords49, 3, [0, 3, 4]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group30_pathWords49.checked 20100586490391 = true from checked_of_cells (cells := group30_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w182, some w390, none, some w3880, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, some w2155,
  some w11643, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, some w62, none, none, none, none, none, none, some w4, some w211, some w1176,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w483, some w749, some w1523,
  some w79, some w41, none, none, some w17, some w359, some w15, none, none, none, none, none,
  none, none, none, some w14938, some w3653, some w277, some w4155, some w512, some w16, some w445, none, none,
  none, none, some w73, some w22, some w6466, some w407, some w639, some w326, none, none, none, none,
  none, some w87, some w21, some w618, some w1240, some w2126, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6841, none, none, none, some w4123, none,
  none, none, none, none, none, none, none, none, some w12634
]
private def group30_pathWords50 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 434906896945, 517986402865, 0, 654752180785,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 298141118995, 362565628435, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146415685, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27181750833, 32374150177, 36950065713,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18968244755, 23263212051, 27181681059,
  32374145555, 36950065683, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 32247096916, 36946736724, 40926589220, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40926589509, 43774408261, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1453950756, 0, 0, 0, 2557911844, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2590474821
]⟩

private def group30_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100586496535, group30_pathWords50, 3, [3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group30_pathWords50.checked 20100586496535 = true from checked_of_cells (cells := group30_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w658, some w740, some w3, some w19389, some w84, some w30843, none, some w3317, some w4867, none, none,
  none, some w2, none, some w83, none, none, some w3316, none, none, none, none, none,
  some w19388, none, some w30842, none, some w19831, some w741, none, none, none, none, some w4189, none,
  some w72, none, some w62, none, none, none, none, none, none, some w3705, none, some w252,
  some w31834, none, none, none, none, none, none, none, none, none, some w260, none,
  none, none, none, none, none, none, none, some w186, some w19746, none, none, none,
  none, none, none, none, none, none, some w429, none, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, some w18003, some w18062, some w26257, some w202, some w2075, some w27103, some w4353,
  some w19011, some w4831, none, none, some w3142, some w51, some w203, some w692, none, some w5012, some w7941, none,
  none, none, none, some w26256, some w18177, none, some w27104, none, some w2895, some w19168, none, none,
  none, none, some w26511, some w5247, some w582, some w266, some w584, some w326, none, none, none, none,
  none, some w27008, some w3984, some w4358, some w3679, none, none, none, none, none, none, none,
  none, none, some w3288, some w3411, none, none, none, none, none, none, none, some w2502,
  some w2024, none, none, none, none, none, none, none, none, none, some w2546, some w1769,
  none, none, none, none, none, none, none, none, none, some w2300, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17400, none, some w1759, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w17708
]
private def group30_pathWords51 : PathTable 10 := ⟨#[
  0, 164625947185, 251665864225, 298089816865, 362800636465, 434991899425, 499670155825, 0, 654786863905,
  728118944305, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  654786863890, 0, 0, 0, 0, 0, 362800636435, 0, 499670155795,
  0, 663124148755, 728118944275, 0, 0, 0, 0, 369924675700, 0,
  517982987860, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  421236672325, 0, 591146411845, 653392504645, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 662249698390, 0, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 653392504135, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10859407921, 15675455521, 19203252785, 22675039009, 27186993713, 31229384737, 36311573281,
  41445259297, 45507434017, 0, 0, 15729116514, 18630613554, 22675038994, 27186993714, 0,
  36311573266, 40924178994, 0, 0, 0, 0, 19203252755, 22675039779, 0,
  31229384739, 0, 40924176915, 44648858131, 0, 0, 0, 0, 23256442996,
  26327292020, 32373941844, 36946650708, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 28505704261, 32373936741, 36946732869, 41390597957, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 41392043094, 43774407766, 0, 0,
  0, 0, 0, 0, 0, 36946732359, 41390597447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391903864, 43774268536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43795171209, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1951834913,
  0, 2557911841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586993991
]⟩

private def group30_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100586686983, group30_pathWords51, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group30_pathWords51.checked 20100586686983 = true from checked_of_cells (cells := group30_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w1456, none,
  some w3443, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w3570, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4132, some w4765, some w2969, some w14, none, some w4787, some w188,
  some w5841, some w1404, none, none, some w17, some w2968, some w15, none, some w254, none, some w267, none,
  none, none, none, none, none, none, some w1271, some w512, some w16, some w92, none, none,
  none, none, some w4332, some w22, some w2022, none, some w4616, some w165, none, none, none, none,
  none, some w4578, some w21, some w2447, some w160, some w4384, none, none, none, none, none, none,
  some w96, some w23, none, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w4378, some w37,
  none, none, none, none, none, none, none, none, none, some w4180, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2066, none, some w4975, some w1194, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2113, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6874
]
private def group30_pathWords52 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517986259525, 0, 663161606725, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 663123792775, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754548273, 15194280993, 18633818913, 23211909921, 0, 32273486881, 36946990113,
  40863421473, 45503370273, 0, 0, 15729124674, 18633818898, 23211909906, 0, 32373957954,
  0, 41398265154, 0, 0, 0, 0, 0, 0, 0,
  32374150179, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23263195428,
  27793174820, 32374141220, 0, 41447600420, 45507555620, 0, 0, 0, 0,
  0, 28613743173, 32373936709, 36949922373, 40926122565, 44686316101, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41445237048, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44648502153, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990398533, 0, 2590184005, 2843939397, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553431399, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2790531977
]⟩

private def group30_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100590621207, group30_pathWords52, 3, [4, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group30_pathWords52.checked 20100590621207 = true from checked_of_cells (cells := group30_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w132, none, none, some w11, none, none,
  some w26, some w2, some w285, none, some w131, none, none, some w50, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w8043, none,
  some w834, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14966, some w245, some w3982, some w188,
  some w4000, some w1750, none, none, some w17, some w51, some w14965, some w258, some w3981, some w607, some w4173, some w1749,
  none, none, none, none, some w4333, none, some w5005, some w512, some w16, some w93, none, none,
  none, none, some w201, some w82, some w8526, none, some w1315, some w546, none, none, none, none,
  none, some w239, some w86, some w8560, some w564, some w1274, none, none, none, none, none, none,
  some w232, some w90, some w1873, none, none, none, none, none, none, none, none, some w268,
  some w113, some w1796, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w11170, some w17940, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25331
]
private def group30_pathWords53 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 508224447265, 0, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 508224447250, 0,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517986263365, 0, 654825431365, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 22692913953, 27188110113, 32285041441, 36946990113,
  40874976033, 45504357153, 0, 0, 15729124674, 18630613554, 22692913938, 27188110098, 32285041426,
  36946990098, 40874976018, 45504357138, 0, 0, 0, 0, 23263199763, 0,
  31853134355, 36950065683, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32374141460, 0, 40926589460, 45507555860, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36949926213, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41391573110, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45504140135, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2590187845, 2844005221, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2788299913
]⟩

private def group30_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100599009823, group30_pathWords53, 3, [4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group30_pathWords53.checked 20100599009823 = true from checked_of_cells (cells := group30_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w713, none, none, some w13, none, none,
  none, some w2, none, none, some w712, none, none, some w12, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w1456, none,
  some w263, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w10132, some w245, some w11366, some w1287,
  some w80, some w1750, none, none, some w17, some w51, some w10131, some w258, some w11365, some w1314, some w85, some w1749,
  none, none, none, none, some w4333, none, some w5005, some w512, some w16, some w92, none, none,
  none, none, some w73, some w22, some w2022, none, some w639, some w165, none, none, none, none,
  none, some w87, some w21, some w2447, some w160, some w475, none, none, none, none, none, none,
  some w96, some w23, some w882, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1796, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1614, some w2066, none, none, none, none, none,
  none, none, none, none, some w4750
]
private def group30_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 517986403105, 0, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 517986403090, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517986259525, 0, 654825427525, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23263200033, 27188110113, 31853134625, 36950065953,
  40926266145, 45504357153, 0, 0, 15729124674, 18630613554, 23263200018, 27188110098, 31853134610,
  36950065938, 40926266130, 45504357138, 0, 0, 0, 0, 23263199763, 0,
  31853134355, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32374141220, 0, 40926589220, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36949922373, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590070, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45504140135, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073477, 1990398533, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371862
]⟩

private def group30_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100599009847, group30_pathWords54, 3, [4, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group30_pathWords54.checked 20100599009847 = true from checked_of_cells (cells := group30_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w132, none, none, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, none, none, none, none, none, none, some w4, some w1456, none,
  some w263, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w1163, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1519, some w14966, some w245, some w3982, some w188,
  some w4000, some w1750, none, none, some w17, some w51, some w14965, some w258, some w3981, none, some w4173, some w1749,
  none, none, none, some w3144, some w4333, none, some w5005, some w512, some w16, some w92, none, none,
  none, none, some w73, some w22, some w2022, none, some w639, some w165, none, none, none, none,
  none, some w87, some w21, some w2447, some w160, some w475, none, none, none, none, none, none,
  some w96, some w23, some w1623, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1796, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17499, some w8426, none, none, none, none, none, none, none,
  none, none, some w11166
]
private def group30_pathWords55 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508224447265, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 517986259525, 0, 654825427525, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249686375, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18626549793, 22692913953, 27188110113, 32285041441, 36946990113,
  40874976033, 45504357153, 0, 0, 15729124674, 18630613554, 22692913938, 27188110098, 32285041426,
  0, 40874976018, 45504357138, 0, 0, 0, 18633818643, 23263199763, 0,
  31853134355, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32374141220, 0, 40926589220, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36949922373, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390605398, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45504140135, 0,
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
  0, 0, 0, 0, 0, 0, 2216770151, 2554467175, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587251752
]⟩

private def group30_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100603204119, group30_pathWords55, 3, [6, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group30_pathWords55.checked 20100603204119 = true from checked_of_cells (cells := group30_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, some w109,
  some w8042, none, some w1801, some w801, none, none, none, none, none, some w4, some w1456, none,
  some w263, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, none, some w749, some w188,
  some w79, some w41, none, none, some w17, some w349, some w15, none, some w254, none, none, none,
  none, none, none, some w522, none, none, some w3280, some w512, some w16, some w392, none, none,
  none, none, some w510, some w22, some w2022, some w10248, some w639, some w165, none, none, none, none,
  none, some w146, some w7896, some w2447, some w2215, some w897, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2281, none, some w10001, none, none, none,
  none, none, none, none, none, none, some w17456
]
private def group30_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517986259540, 0, 654825427540, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 517986259525, 0, 654825427525, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 0, 32374150177, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 32373957954,
  0, 0, 0, 0, 0, 0, 17807411619, 0, 0,
  32374149651, 36950065683, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 32374141220, 36949922388, 40926589220, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32374141221, 36949922373, 40926589221, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1451860772, 0, 2020225316, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2020225317
]⟩

private def group30_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100649341591, group30_pathWords56, 3, [3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group30_pathWords56.checked 20100649341591 = true from checked_of_cells (cells := group30_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w1452, some w1, some w3, some w137, none, some w390, none, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, some w109,
  some w1698, none, some w1801, none, none, none, none, none, none, some w4, some w198, none,
  some w263, none, none, none, none, none, none, none, some w1454, none, none, none,
  none, none, none, none, none, none, none, some w1529, some w8726, none, none, none,
  none, none, none, none, none, none, some w1512, none, none, none, none, none,
  none, none, none, none, none, some w1532, none, none, none, none, none, none,
  none, none, none, none, none, some w11243, some w489, some w342, some w2535, none, some w749, some w1523,
  some w79, some w41, none, none, some w17, some w349, some w2592, none, none, none, none, none,
  none, none, none, some w522, some w5241, none, some w4155, some w512, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, some w6132, some w639, none, none, none, none, none,
  none, some w146, some w1945, some w618, some w2215, none, none, none, none, none, none, none,
  some w321, some w2759, none, none, none, none, none, none, none, none, none, some w376,
  some w2896, some w11562, none, none, none, none, none, none, none, none, some w11511, some w3292,
  none, none, none, none, none, none, none, none, none, some w11563, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6387,
  some w1640, none, some w850, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2281, none, some w10001, none, none, none,
  none, none, none, none, none, none, some w17456
]
private def group30_pathWords57 : PathTable 10 := ⟨#[
  0, 160096098865, 251665994785, 298089816865, 362514326305, 0, 517986402865, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  509115306580, 0, 654825427540, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146407015, 662249490055, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249490040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700387190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10006075953, 15729054753, 18631729953, 22658261793, 0, 32374150177, 36950065713,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 22658261778, 0, 0,
  0, 0, 0, 0, 0, 0, 17807411619, 22085601699, 0,
  32374145555, 36950065683, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 36350136916, 40926589220, 0, 0, 0, 0, 0,
  0, 27793174821, 31819706661, 36350136901, 40926589221, 0, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650438, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390593127, 43774199431, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593128, 43774199416,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774199433, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1183425313, 1451860769, 0, 1988731681,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1451860772, 0, 2020225316, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2020225317
]⟩

private def group30_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100649345687, group30_pathWords57, 3, [0, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group30_pathWords57.checked 20100649345687 = true from checked_of_cells (cells := group30_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w59, none, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w1456, none,
  some w263, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w2535, none, some w749, some w188,
  some w79, some w41, none, none, some w17, some w349, some w2592, none, some w254, none, none, none,
  none, none, none, none, none, none, some w4155, some w512, some w16, some w392, none, none,
  none, none, some w510, some w22, some w2022, none, some w639, some w165, none, none, none, none,
  none, some w671, some w5258, some w2447, some w160, some w2084, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1640, none, some w6057, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3377
]
private def group30_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983327265, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517986259525, 0, 654825427525, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 22658261793, 0, 32374150177, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 22658261778, 0, 32373957954,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  32374145555, 36950065683, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 32374141220, 0, 40926589220, 45507555620, 0, 0, 0, 0,
  0, 28078969413, 32323605061, 36949922373, 40926122565, 45506302533, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1451860769, 0, 2023383841,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2019758661
]⟩

private def group30_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100649349655, group30_pathWords58, 3, [0, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group30_pathWords58.checked 20100649349655 = true from checked_of_cells (cells := group30_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w390, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, some w109,
  some w1698, none, some w1801, none, none, none, none, none, none, some w4, some w198, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w483, some w749, some w1523,
  some w79, some w41, none, none, some w17, some w349, some w15, none, none, none, none, none,
  none, none, none, some w3144, none, none, some w3280, some w512, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, some w6132, some w639, some w326, none, none, none, none,
  none, some w146, some w1945, some w618, some w2215, none, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7251,
  none, none, some w850, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w10001
]
private def group30_pathWords59 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517986402865, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  509115306580, 0, 654825427540, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27181750833, 32374150177, 36950065713,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18633818643, 0, 0,
  32374149651, 36950065683, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 36350136916, 40926589220, 43774408276, 0, 0, 0, 0,
  0, 27793174821, 31819706661, 36350136901, 40926589221, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164613665, 0, 0, 1988731681,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2020225316
]⟩

private def group30_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100653531799, group30_pathWords59, 3, [0, 3, 6]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group30_pathWords59.checked 20100653531799 = true from checked_of_cells (cells := group30_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w390, none, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, none, none, none, none, none, none, some w4, some w198, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w2535, some w483, some w749, some w1523,
  some w79, some w41, none, none, some w17, some w349, some w2592, none, none, none, none, none,
  none, none, none, some w3144, some w14960, none, some w4155, some w512, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, some w639, some w326, none, none, none, none,
  none, some w671, some w5258, some w618, some w5842, some w2126, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1640, none, some w850, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2066
]
private def group30_pathWords60 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517986402865, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 22658261793, 27181750833, 32374150177, 36950065713,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 22658261778, 0, 0,
  0, 0, 0, 0, 0, 0, 18633818643, 22660350483, 0,
  32374145555, 36950065683, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 40926589220, 43774408276, 0, 0, 0, 0,
  0, 28078969413, 32323605061, 36350136901, 40913539653, 43774408261, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1451860769, 0, 1988731681,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990398533
]⟩

private def group30_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100653539863, group30_pathWords60, 3, [0, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group30_pathWords60.checked 20100653539863 = true from checked_of_cells (cells := group30_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3302, none, some w59, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, some w109,
  some w8042, none, some w1801, some w801, none, none, none, none, none, some w4, some w1456, none,
  some w263, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w291, some w14, none, some w749, some w188,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w254, none, none, none,
  none, none, none, some w134, some w6894, none, some w3280, some w512, some w16, some w176, none, none,
  none, none, some w73, some w22, some w2022, some w10248, some w639, some w165, none, none, none, none,
  none, some w146, some w7896, some w2447, some w2215, some w897, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, some w3293, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w4117, none, some w6057, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2282
]
private def group30_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361473993265, 0, 517983327265, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517986259540, 0, 654825427540, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 517986259525, 0, 654825427525, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611505, 23211909921, 0, 32374150177, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  0, 0, 0, 0, 0, 0, 18630611475, 22592124579, 0,
  32374149651, 36950065683, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32374141220, 36949922388, 40926589220, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32374141221, 36949922373, 40926589221, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43861158279, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450742321, 0, 2023383841,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371045
]⟩

private def group30_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20101119103639, group30_pathWords61, 3, [0, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group30_pathWords61.checked 20101119103639 = true from checked_of_cells (cells := group30_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w59, some w148, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  some w3189, none, none, some w135, none, none, none, none, none, some w4, some w1456, none,
  some w263, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, none, some w749, some w188,
  some w79, some w41, none, none, some w17, some w359, some w15, none, some w254, none, none, none,
  none, none, none, some w134, some w2330, none, some w4155, some w512, some w16, some w445, none, none,
  none, none, some w73, some w22, some w2022, some w9300, some w639, some w165, none, none, none, none,
  none, some w87, some w21, some w2447, some w160, some w475, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, some w3293, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w4306, none, some w6057, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2066
]
private def group30_pathWords62 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983327265, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517846836820, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 517986259525, 0, 654825427525, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 0, 32374150177, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 32373957954,
  0, 0, 0, 0, 0, 0, 18630611475, 22657143315, 0,
  32374145555, 36950065683, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 32374141220, 36810499668, 40926589220, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36949922373, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 43861158279, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416071457, 0, 2023383841,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990398533
]⟩

private def group30_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20101119111703, group30_pathWords62, 3, [0, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group30_pathWords62.checked 20101119111703 = true from checked_of_cells (cells := group30_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group30_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3302, some w182, some w390, some w148, some w3880, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w2155,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  some w3189, some w97, some w3438, some w135, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3968, some w14, none, some w749, some w1523,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, none, none, none,
  none, none, none, some w134, some w3653, some w277, some w1271, some w512, some w16, some w92, none, none,
  none, none, some w73, some w22, some w6470, some w407, some w639, some w474, none, none, none, none,
  none, some w87, some w21, some w618, some w1240, some w588, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, none, some w7798, some w1759, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3809, some w4123, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6863
]
private def group30_pathWords63 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361473993265, 434906896945, 517986402865, 581519448625, 654752180785,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298141118995, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517846836820, 591146415700, 654748919380, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18633819937, 23211909921, 0, 32374150177, 36950065713,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 23263212051, 27181681059,
  32374150179, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32365586004, 36946736724, 40926589220, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40926589509, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 0,
  2309379105, 2557911841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271883556, 2557911844, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2590327416
]⟩

private def group30_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20101119164951, group30_pathWords63, 3, [0, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group30_pathWords63.checked 20101119164951 = true from checked_of_cells (cells := group30_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch78 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group30_seed0, group30_seed1, group30_seed2, group30_seed3, group30_seed4, group30_seed5, group30_seed6, group30_seed7, group30_seed8, group30_seed9, group30_seed10, group30_seed11, group30_seed12, group30_seed13, group30_seed14, group30_seed15, group30_seed16, group30_seed17, group30_seed18, group30_seed19, group30_seed20, group30_seed21, group30_seed22, group30_seed23, group30_seed24, group30_seed25, group30_seed26, group30_seed27, group30_seed28, group30_seed29, group30_seed30, group30_seed31, group30_seed32, group30_seed33, group30_seed34, group30_seed35, group30_seed36, group30_seed37, group30_seed38, group30_seed39, group30_seed40, group30_seed41, group30_seed42, group30_seed43, group30_seed44, group30_seed45, group30_seed46, group30_seed47, group30_seed48, group30_seed49, group30_seed50, group30_seed51, group30_seed52, group30_seed53, group30_seed54, group30_seed55, group30_seed56, group30_seed57, group30_seed58, group30_seed59, group30_seed60, group30_seed61, group30_seed62, group30_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end
