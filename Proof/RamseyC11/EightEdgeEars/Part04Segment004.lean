module
import all RamseyC11.EightEdgeEars.Part01
import all RamseyC11.CliqueEarChecking
import all RamseyC11.FiveClique.Part02
import all RamseyC11.TriangleFree.Part01

import all RamseyC11.EightEdgeEars.Part04Segment003


section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group7_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w137, some w994, none, none, some w765, some w13, none, none,
  none, some w2, some w136, none, none, none, some w764, some w12, none, none, none, some w25,
  some w744, none, none, none, none, none, none, none, none, none, some w77, none,
  none, some w426, some w6214, none, none, none, none, none, none, some w66, some w1405, some w5343,
  some w31981, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1329, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1897, none, some w372, some w3971, none, none, none,
  some w80, none, none, none, none, some w399, some w5524, none, none, none, some w85, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w2210, none, none, none, some w1226, none, none, none, none, none,
  none, none, none, none, some w10285, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14453, none, some w9098,
  some w2869, none, none, none, some w4122, none, none, none, none, some w11058, some w6046, none,
  none, none, some w8432, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w12497, none, none, none, some w14706, none,
  none, none, none, none, none, none, none, none, some w6412
]
private def group7_pathWords0 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 362514326305, 434923674145, 0, 0, 663696524065,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591129704020, 655554213460, 0, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 591129704005, 655554213445, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 655554200935, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11416261681, 0, 18630615841, 22657147681, 0, 0, 0,
  40926266145, 0, 0, 0, 0, 18630615826, 22657147666, 0, 0,
  0, 40926266130, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211942196,
  0, 0, 0, 41373890132, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 41373890117, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 713516081, 0, 1182311201, 1450746657, 0, 0,
  0, 2557887265, 0, 0, 0, 0, 1182311186, 1450746642, 0,
  0, 0, 2557887250, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450746420, 0, 0, 0, 2586015316, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2560758597
]⟩

private def group7_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26835091087911, group7_pathWords0, 2, [0, 1, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group7_pathWords0.checked 26835091087911 = true from checked_of_cells (cells := group7_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w797, none, some w721, some w765, some w13, none, none,
  none, some w2, none, none, none, none, some w764, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  none, some w97, some w2463, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w19837, some w758,
  none, none, none, none, none, none, none, some w81, some w1329, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1897, some w2438, some w372, some w14, some w26723, none, some w18775,
  some w80, some w1346, none, none, some w183, some w399, some w15, some w1550, none, some w1199, some w85, some w1367,
  none, none, none, some w1642, some w111, none, none, some w2150, some w28637, none, none, none,
  none, none, some w2210, some w168, none, some w3541, some w343, none, none, none, none, none,
  none, some w2496, some w169, some w284, some w19025, some w1100, none, none, none, none, none, none,
  some w2540, some w174, some w1175, some w19195, none, none, none, none, none, none, none, some w2678,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, some w2163, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1868
]
private def group7_pathWords1 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434926880545, 0, 591149754145, 663696524065,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591146415700, 655570925140, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 663692063830, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 655554200935, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11416261681, 14049315361, 18630615841, 23211909921, 27182925601, 0, 37098972961,
  40926266145, 45221233441, 0, 0, 14049315234, 18630615826, 23211909906, 27182930034, 0,
  36946859634, 40926266130, 45221233426, 0, 0, 0, 18630615571, 23211909651, 0,
  0, 36946011459, 40972543299, 0, 0, 0, 0, 0, 23211942196,
  27793170740, 0, 37095634516, 41390601812, 0, 0, 0, 0, 0,
  0, 27793691461, 32373871429, 36946650981, 41480753989, 45507285829, 0, 0, 0,
  0, 0, 0, 32382202966, 36945605718, 40921805910, 45216773206, 0, 0,
  0, 0, 0, 0, 0, 37078910311, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 2557891633, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587121272
]⟩

private def group7_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26835091014183, group7_pathWords1, 3, [0, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group7_pathWords1.checked 26835091014183 = true from checked_of_cells (cells := group7_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w84, none, none, none, none, none, none,
  some w26, some w2, none, some w83, none, none, some w1277, some w50, none, none, none, none,
  none, none, none, none, some w1336, some w56, none, none, none, none, some w27, none,
  none, some w311, some w5627, none, none, none, none, none, none, some w31, none, some w694,
  some w9481, none, none, none, none, none, none, none, some w34, some w3001, some w31990, none,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3140, some w130, some w372, some w202, some w3150, none, none,
  none, none, none, none, some w1518, some w399, some w203, some w3390, none, none, some w1821, some w88,
  none, none, none, none, none, some w3655, none, none, some w1850, some w93, none, none,
  none, none, some w1919, some w82, none, some w8563, some w928, none, none, none, none, none,
  none, some w2118, some w86, some w4164, some w28643, none, none, none, none, none, none, none,
  some w2120, some w90, some w1947, none, none, none, none, none, none, none, none, some w2124,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w23903, none, some w1686, some w10047, none, none, none,
  none, none, none, none, none, some w17593, some w1165, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6070
]
private def group7_pathWords2 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 434991899425, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434991899410, 0, 0,
  663696523570, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523555, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 655571908180, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 655571896165, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147398230, 655571907670, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9571886401, 15729124673, 18630615841, 22675039009, 27186996001, 0, 0,
  0, 0, 0, 0, 15711228946, 18630615826, 22675038994, 27186995986, 0,
  0, 41481032722, 45507564562, 0, 0, 0, 0, 0, 27180632483,
  0, 0, 41481032723, 45507564563, 0, 0, 0, 0, 23211946516,
  27793175060, 0, 37096617556, 41391584852, 0, 0, 0, 0, 0,
  0, 27793760581, 32373940549, 36946712389, 40973244229, 0, 0, 0, 0,
  0, 0, 0, 32383308886, 36946711638, 40973243478, 0, 0, 0,
  0, 0, 0, 0, 0, 37096605031, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737109829, 0, 2309169477, 2560827717, 0, 0, 0,
  0, 0, 0, 0, 0, 2318537814, 2586973270, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586973304
]⟩

private def group7_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697652290063, group7_pathWords2, 3, [4, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group7_pathWords2.checked 26697652290063 = true from checked_of_cells (cells := group7_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, none, some w994, none, none, some w765, some w13, none, none,
  none, none, none, none, none, none, some w764, some w12, none, none, none, some w25,
  none, some w322, none, none, none, none, none, none, none, none, some w77, none,
  none, some w426, some w6214, none, none, none, none, none, none, some w66, none, some w967,
  some w9480, none, none, none, none, none, none, none, some w74, some w3435, some w31980, none,
  none, none, none, none, none, none, none, some w81, some w1329, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1897, some w2438, some w209, some w5523, some w11318, none, none,
  some w80, some w1346, none, none, some w183, none, none, some w1725, none, none, some w85, some w1367,
  none, none, none, some w1642, some w1120, some w10142, none, none, none, none, none, none,
  none, none, some w2210, some w168, none, some w10254, some w1226, none, none, none, none, none,
  none, some w2496, some w169, some w5833, some w28634, none, none, none, none, none, none, none,
  some w2540, some w174, some w2342, none, none, none, none, none, none, none, none, some w2678,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w12527, none, some w2111, some w6412, none, none, none,
  none, none, none, none, none, some w14671, some w1670, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4318
]
private def group7_pathWords3 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 434923674145, 0, 0, 663696524065,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591129704020, 655554213460, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 591129692005, 655554201445, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129703510, 655554212950, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 655554200935, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11416261681, 14049315361, 18630613537, 22606813729, 27182729761, 0, 0,
  40926266145, 45221233441, 0, 0, 14049315234, 0, 0, 27182729634, 0,
  0, 40926266130, 45221233426, 0, 0, 0, 18630615571, 22675038739, 27186995731,
  0, 0, 0, 0, 0, 0, 0, 0, 23211942196,
  27793170740, 0, 37078922836, 41373890132, 0, 0, 0, 0, 0,
  0, 27793691461, 32373871429, 36945606469, 40972138309, 0, 0, 0, 0,
  0, 0, 0, 32382202966, 36945605718, 40972137558, 0, 0, 0,
  0, 0, 0, 0, 0, 37078910311, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737106245, 0, 2309100357, 2560758597, 0, 0, 0,
  0, 0, 0, 0, 0, 2317431894, 2585867350, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585867384
]⟩

private def group7_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26560213434919, group7_pathWords3, 3, [4, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group7_pathWords3.checked 26560213434919 = true from checked_of_cells (cells := group7_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w24, some w8000, some w15518, some w8004, some w15548, none, none, some w765, some w13, none, none,
  none, none, none, none, none, none, some w764, some w12, none, none, none, some w5316,
  some w744, some w5607, none, none, none, none, none, none, none, none, some w77, some w1162,
  none, none, none, none, none, none, none, none, none, some w66, some w1405, some w8704,
  some w31975, none, none, none, none, none, none, none, some w74, some w1245, some w8068, none,
  none, none, none, none, none, none, none, some w8053, some w31974, none, none, none,
  none, none, none, none, none, none, some w8070, none, none, none, none, none,
  none, none, none, none, none, some w8079, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w7312, some w14995, none, none,
  some w80, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2496, none, none, some w18914, none, none, none, none, none, none, none,
  none, none, some w2342, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w17299, some w23808, none, none, some w2738, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w12527, none, none, some w6412, none, none, none,
  none, none, none, none, none, none, some w24741
]
private def group7_pathWords4 : PathTable 10 := ⟨#[
  0, 182946518065, 225040701985, 302116348465, 362514326065, 430965367345, 0, 0, 663696524065,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 302116348435, 362514326035, 430965367315, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 591129691765, 655554201205, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 655554200950, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691735, 655554201175, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982045560, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108078985,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 22657145377, 26935335457, 0, 0,
  40926266145, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793691461, 0, 0, 40972137573, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 40972137558, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416071713, 1683458593, 0,
  0, 2557821729, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737106245, 0, 0, 2560758597, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2560758598
]⟩

private def group7_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26560213574183, group7_pathWords4, 2, [0, 4, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group7_pathWords4.checked 26560213574183 = true from checked_of_cells (cells := group7_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w845, none, none, some w1277, some w50, none, none, none, some w25,
  none, some w1527, none, none, some w1336, some w56, none, none, none, none, some w27, some w782,
  none, some w311, some w5627, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, some w8724, none,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1518, some w399, none, some w303, none, none, some w1821, none,
  none, none, none, some w1642, none, some w1121, none, none, some w1850, none, none, none,
  none, none, none, some w12857, none, none, some w928, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1947, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w12457, some w7769, none, some w12515,
  none, none, some w398, none, none, none, none, some w14490, none, some w17361, none, none,
  some w611, none, none, none, none, none, none, some w14559, none, none, some w7807, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165
]
private def group7_pathWords5 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434890119730, 0, 0,
  663696523570, 728121033010, 0, 0, 0, 298089816595, 0, 434890119715, 0,
  0, 663696523555, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 591147398740, 655571908180, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 655571895670, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15711228946, 18630615826, 0, 27238441746, 0,
  0, 41481032722, 0, 0, 0, 0, 18630615571, 0, 27238441491,
  0, 0, 41481032723, 0, 0, 0, 0, 0, 0,
  27238478356, 0, 0, 41391584852, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 40973243478, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 981947410, 1165533970, 0, 1702404882,
  0, 0, 2557891602, 0, 0, 0, 0, 1165533715, 0,
  1702404627, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 1737110036, 0, 0, 2585884244, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270
]⟩

private def group7_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26835091505679, group7_pathWords5, 2, [1, 2, 3, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group7_pathWords5.checked 26835091505679 = true from checked_of_cells (cells := group7_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w84, none, none, some w765, some w13, none, none,
  none, some w2, none, some w83, none, none, some w764, some w12, none, none, none, some w25,
  none, some w322, none, none, none, none, none, none, none, none, some w77, some w1162,
  none, none, none, none, none, none, none, none, none, some w66, none, some w967,
  some w9480, none, none, none, none, none, none, none, some w74, some w8705, some w31976, none,
  none, none, none, none, none, none, none, some w81, some w1329, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1897, some w2438, some w372, some w202, some w3150, none, some w526,
  some w80, some w1346, none, none, some w183, some w399, some w203, some w3390, none, none, some w85, some w1367,
  none, none, none, some w1642, some w1120, some w10142, none, none, none, none, none, none,
  none, none, some w2210, some w12856, none, none, none, none, none, none, none, none,
  none, some w2496, some w169, some w13060, some w2299, none, none, none, none, none, none, none,
  some w2540, some w174, some w2342, none, none, none, none, none, none, none, none, some w1521,
  some w18913, none, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1822, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w12527, none, some w2111, some w6412, none, none, none,
  none, none, none, none, none, some w14671, some w1670, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4318
]
private def group7_pathWords6 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434991899425, 0, 0, 663696524065,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 591129692005, 655554201445, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691990, 655554201430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 655554200935, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11416261681, 14049315361, 18630615841, 22675039009, 27186996001, 0, 36344969761,
  40926266145, 45221233441, 0, 0, 14049315234, 18630615826, 22675038994, 27186995986, 0,
  0, 40926266130, 45221233426, 0, 0, 0, 18630615571, 22675038739, 27186995731,
  0, 0, 0, 0, 0, 0, 0, 0, 23211942196,
  27238474036, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793691461, 32373871429, 37078910821, 41373878117, 0, 0, 0, 0,
  0, 0, 0, 32382202966, 36945605718, 40972137558, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 40972137559, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737106245, 0, 2309100357, 2560758597, 0, 0, 0,
  0, 0, 0, 0, 0, 2317431894, 2585867350, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585867384
]⟩

private def group7_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26835091735079, group7_pathWords6, 3, [4, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group7_pathWords6.checked 26835091735079 = true from checked_of_cells (cells := group7_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, none, some w1111, none, some w1277, some w50, none, none, none, some w25,
  none, none, some w1556, none, some w1336, some w56, none, none, none, none, some w27, some w344,
  none, none, some w598, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w372, some w14, none, none, none,
  none, none, none, none, some w1518, some w399, some w15, some w1618, some w15076, some w913, some w1821, some w88,
  none, none, none, some w1642, some w111, some w2287, some w15075, some w881, some w1850, some w93, none, none,
  none, none, some w1919, some w82, some w895, none, some w2449, some w1009, none, none, none, none,
  none, some w400, some w86, none, some w1057, none, none, none, none, none, none, none,
  some w479, some w90, some w1947, none, none, none, none, none, none, none, none, some w662,
  some w11496, none, none, none, none, none, none, none, none, none, some w711, some w114,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3950, none, none, none, none,
  some w611, none, none, none, none, none, none, none, none, none, some w12638
]
private def group7_pathWords7 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 508217039410, 0,
  663696523570, 728121033010, 0, 0, 0, 298089816595, 0, 0, 508217039395,
  0, 663696523555, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630615841, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 15711228946, 18630615826, 23211909906, 27180702258, 31763565106,
  36344959906, 41481032722, 45507564562, 0, 0, 0, 18630615571, 23211909651, 27180702243,
  31763565091, 36344959651, 41481032723, 45507564563, 0, 0, 0, 0, 23211946516,
  27793175060, 32373940564, 0, 41374217812, 43790136916, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 0, 41391589221, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 40973243478, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 40973243751, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164411171, 0,
  0, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2592564500
]⟩

private def group7_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26835093045839, group7_pathWords7, 3, [2, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group7_pathWords7.checked 26835093045839 = true from checked_of_cells (cells := group7_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w845, some w1111, none, some w1277, some w50, none, none, none, some w25,
  none, some w1527, some w1556, none, some w1336, some w56, none, none, none, none, some w27, none,
  none, some w311, some w5627, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w372, some w14, none, none, none,
  none, none, none, none, some w1518, some w399, some w15, some w10138, some w15076, some w913, some w1821, some w88,
  none, none, none, some w1642, some w111, some w18266, some w15075, some w881, some w1850, some w93, none, none,
  none, none, some w1919, some w82, none, some w8563, some w928, some w1009, none, none, none, none,
  none, some w2118, some w86, some w958, some w13119, none, none, none, none, none, none, none,
  some w2120, some w90, some w1947, none, none, none, none, none, none, none, none, some w2124,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3950, none, none, none, none,
  some w611, none, none, none, none, none, none, none, none, none, some w7807
]
private def group7_pathWords8 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434890119730, 508217039410, 0,
  663696523570, 728121033010, 0, 0, 0, 298089816595, 0, 434890119715, 508217039395,
  0, 663696523555, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 655571908180, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630615841, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 15711228946, 18630615826, 23211909906, 27180632626, 31763565106,
  36344959906, 41481032722, 45507564562, 0, 0, 0, 18630615571, 23211909651, 27180632611,
  31763565091, 36344959651, 41481032723, 45507564563, 0, 0, 0, 0, 23211946516,
  27793175060, 0, 37096617556, 41391584852, 43790136916, 0, 0, 0, 0,
  0, 27793760581, 32373940549, 36946712421, 40973244261, 0, 0, 0, 0,
  0, 0, 0, 32383308886, 36946711638, 40973243478, 0, 0, 0,
  0, 0, 0, 0, 0, 37096605031, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164411171, 0,
  0, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2585884244
]⟩

private def group7_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26835093078543, group7_pathWords8, 3, [2, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group7_pathWords8.checked 26835093078543 = true from checked_of_cells (cells := group7_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w24, some w1, some w3, some w78, none, some w440, none, some w765, some w13, none, none,
  none, some w2, none, none, none, none, some w764, some w12, none, none, none, some w25,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  some w112, none, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1897, some w505, some w372, some w14, some w3270, some w275, some w526,
  some w80, some w1346, none, none, some w17, some w399, some w15, none, some w289, none, some w85, some w1367,
  none, none, none, some w1642, some w111, none, some w1158, none, some w16, some w465, none, none,
  none, none, some w581, some w406, some w3663, none, none, none, none, none, none, none,
  none, some w720, some w21, none, none, none, none, none, none, none, none, none,
  some w763, some w23, some w756, some w1069, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w8402, none, some w7282, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group7_pathWords9 : PathTable 10 := ⟨#[
  0, 182946518065, 251665994785, 298089816865, 371390559265, 0, 508292641825, 0, 663696524065,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11416261681, 15711228961, 18630615841, 23211909921, 27256304673, 31768290081, 36344969761,
  40926266145, 45221233441, 0, 0, 15729124674, 18630615826, 23211909906, 0, 31768290066,
  0, 40926266130, 45221233426, 0, 0, 0, 18630615571, 23211909651, 0,
  31768289811, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27256303908, 31768326436, 0, 0, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985520417,
  0, 2592424737, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group7_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26835124503095, group7_pathWords9, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group7_pathWords9.checked 26835124503095 = true from checked_of_cells (cells := group7_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w704, none, some w5067, none, some w765, some w13, none, none,
  none, none, none, none, none, none, some w764, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w633, none, some w2365, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w812, none,
  none, none, none, none, none, none, none, some w81, some w1329, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1897, some w2438, some w12780, some w26384, some w12847, some w27169, none,
  some w80, some w1346, none, none, some w183, none, some w4329, none, some w11351, none, some w85, some w1367,
  none, none, none, some w1642, some w111, none, some w1158, none, none, none, none, none,
  none, none, some w2210, some w1571, some w9253, some w1143, some w13117, some w9365, none, none, none, none,
  none, some w2496, some w169, none, some w8578, none, none, none, none, none, none, none,
  some w2540, some w174, some w2342, some w1793, none, none, none, none, none, none, none, some w2678,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2735,
  none, none, some w11102, none, some w7282, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w1788, none, some w6069, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w14703
]
private def group7_pathWords10 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 361691126305, 0, 507684362785, 0, 663696524065,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  508292636980, 0, 661982181460, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 655554200935, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11416261681, 14049315361, 18091645473, 22605695521, 26648025633, 31730272801, 0,
  40926266145, 45221233441, 0, 0, 14049315234, 0, 22605695394, 0, 31730272674,
  0, 40926266130, 45221233426, 0, 0, 0, 18630615571, 23211909651, 0,
  31768289811, 0, 0, 0, 0, 0, 0, 0, 23211942196,
  27256299828, 31768322356, 36945606228, 40972138068, 43506890836, 0, 0, 0, 0,
  0, 27793691461, 32373871429, 0, 41373886341, 0, 0, 0, 0,
  0, 0, 0, 32382202966, 36945605718, 40972137558, 43506751606, 0, 0,
  0, 0, 0, 0, 0, 37078910311, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166500641, 0, 0, 1985518113,
  0, 2592424737, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023366964, 0, 2585867860, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2560758631
]⟩

private def group7_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26560246600231, group7_pathWords10, 3, [0, 3, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group7_pathWords10.checked 26560246600231 = true from checked_of_cells (cells := group7_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w11634, none, some w8017, none, none, some w765, some w13, none, none,
  none, none, none, none, none, none, some w764, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w6545,
  some w633, some w426, some w6214, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w812, none,
  none, none, none, none, none, none, none, some w81, some w1329, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1897, some w2438, some w26144, some w5523, some w26804, some w9246, none,
  some w80, some w1346, none, none, some w183, some w11264, none, some w9231, none, none, some w85, some w1367,
  none, none, none, some w1642, some w111, none, some w1158, none, none, none, none, none,
  none, none, some w2210, some w1571, some w9253, some w10254, some w1226, none, none, none, none, none,
  none, some w2496, some w169, some w1218, some w13118, none, none, none, none, none, none, none,
  some w2540, some w174, some w2342, some w1793, none, none, none, none, none, none, none, some w2678,
  some w167, none, none, none, none, none, none, none, none, none, some w6943, some w161,
  none, none, none, none, none, none, none, none, none, some w6952, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w1788, some w24503, some w24933, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17592, some w2434, none, none, none, none, none, none, none,
  none, none, some w7806
]
private def group7_pathWords11 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 289748326945, 0, 443259853345, 0, 0, 663696524065,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 443206506580,
  508292636980, 591129704020, 655554213460, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 655554200935, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11416261681, 14049315361, 18109270561, 22606813729, 27703740961, 30942992929, 0,
  40926266145, 45221233441, 0, 0, 14049315234, 18109270434, 0, 27703740834, 0,
  0, 40926266130, 45221233426, 0, 0, 0, 18630615571, 23211909651, 0,
  31768289811, 0, 0, 0, 0, 0, 0, 0, 23211942196,
  27256299828, 31768322356, 37078922836, 41373890132, 0, 0, 0, 0, 0,
  0, 27793691461, 32373871429, 36945606501, 40972138341, 0, 0, 0, 0,
  0, 0, 0, 32382202966, 36945605718, 40972137558, 43506751606, 0, 0,
  0, 0, 0, 0, 0, 37078910311, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373890136, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506951561, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023366964, 2317579860, 2592433972, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2317567335, 2586002791, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585867352
]⟩

private def group7_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26560246727207, group7_pathWords11, 3, [3, 6, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group7_pathWords11.checked 26560246727207 = true from checked_of_cells (cells := group7_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w24, some w5053, some w383, none, some w387, none, none, some w765, some w13, none, none,
  none, some w382, none, some w386, none, none, some w764, some w12, none, none, none, some w1219,
  none, some w1350, none, none, none, none, none, none, none, none, some w77, none,
  some w633, none, none, none, none, none, none, none, none, some w66, none, some w967,
  some w9480, none, none, none, none, none, none, none, some w74, none, some w3883, none,
  none, none, none, none, none, none, none, some w81, some w1329, none, none, none,
  none, none, none, none, none, none, some w3003, none, none, none, none, none,
  none, none, none, none, none, some w4431, none, none, none, none, none, none,
  none, none, none, none, none, some w1897, some w25953, some w18139, some w202, some w18322, some w2254, some w526,
  some w80, some w1346, none, none, some w9200, some w18138, some w203, some w18321, some w2253, none, some w85, some w1367,
  none, none, none, some w26240, some w1120, some w26821, some w6912, none, none, none, none, none,
  none, none, some w2210, some w1571, some w9253, none, none, none, none, none, none, none,
  none, some w2496, some w169, some w13060, some w2299, none, none, none, none, none, none, none,
  some w2540, some w174, some w2342, some w10307, none, none, none, none, none, none, none, some w2678,
  some w167, none, none, none, none, none, none, none, none, none, some w10286, some w9364,
  none, none, none, none, none, none, none, none, none, some w10311, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1895, none, none, some w7282, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1670
]
private def group7_pathWords12 : PathTable 10 := ⟨#[
  0, 182946518065, 225323817505, 306646197025, 0, 443548279585, 0, 0, 663696524065,
  728121033505, 0, 0, 0, 306646197010, 0, 443548279570, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 306646196755, 0, 443548279315, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  508292636980, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 591129692005, 655554201445, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982050390, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 655554200935, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982049880, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108148105,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11416261681, 14082738721, 19165389601, 22675039009, 27721769761, 31231419169, 36344969761,
  40926266145, 45221233441, 0, 0, 14082738594, 19165389586, 22675038994, 27721769746, 31231419154,
  0, 40926266130, 45221233426, 0, 0, 0, 19165389331, 22675038739, 27721769491,
  31231418899, 0, 0, 0, 0, 0, 0, 0, 23211942196,
  27256299828, 31768322356, 0, 0, 0, 0, 0, 0, 0,
  0, 27793691461, 32373871429, 37078910821, 41373878117, 0, 0, 0, 0,
  0, 0, 0, 32382202966, 36945605718, 40972137558, 43506759766, 0, 0,
  0, 0, 0, 0, 0, 37078910311, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376052824, 43506759256,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541554569, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1736786721, 0,
  0, 2592424737, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2585867350
]⟩

private def group7_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26835124765223, group7_pathWords12, 3, [0, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group7_pathWords12.checked 26835124765223 = true from checked_of_cells (cells := group7_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w24, some w1, some w3, some w78, none, none, none, some w765, some w13, none, none,
  none, some w2, none, none, none, none, some w764, some w12, none, none, none, some w25,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1897, some w505, some w372, some w14, some w448, some w5817, some w526,
  some w80, some w1346, none, none, some w17, some w399, some w15, none, none, none, some w85, some w1367,
  none, none, none, some w1642, some w111, none, none, none, some w16, some w465, none, none,
  none, none, some w581, some w22, some w484, none, none, none, none, none, none, none,
  none, some w720, some w5256, none, none, none, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, some w12456, none,
  none, none, none, none, some w2430, some w10078, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w10030, some w14799, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2164
]
private def group7_pathWords13 : PathTable 10 := ⟨#[
  0, 182946518065, 251665994785, 298089816865, 371390559265, 0, 0, 0, 663696524065,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11416261681, 15711228961, 18630615841, 23211909921, 27793175585, 31819707425, 36344969761,
  40926266145, 45221233441, 0, 0, 15729124674, 18630615826, 23211909906, 0, 0,
  0, 40926266130, 45221233426, 0, 0, 0, 18630615571, 23211909651, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 31819706660, 0, 0, 0, 0, 0, 0, 0,
  0, 27793756741, 31820288581, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 981881889, 0, 0, 0, 0,
  0, 2556773153, 2825208609, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2556772883, 2825208339, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067657
]⟩

private def group7_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26835158057527, group7_pathWords13, 3, [0, 2, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group7_pathWords13.checked 26835158057527 = true from checked_of_cells (cells := group7_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w2131, none, none, none, none, none, none, none, none,
  some w26, some w2130, none, none, none, none, some w1277, some w50, none, none, none, some w10379,
  none, none, none, none, some w1336, some w56, none, none, none, none, some w6979, some w782,
  some w6988, none, none, none, none, none, none, none, none, some w31, some w944, none,
  none, none, none, none, none, none, none, none, some w34, some w906, some w8724, none,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w7008, none, none, none, none, none,
  none, none, none, none, none, some w7013, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w12793, some w3973, some w302, some w3977, none,
  none, none, none, none, some w1518, some w18102, some w4143, some w303, some w5002, some w913, some w1821, some w88,
  none, none, none, some w26190, some w11306, some w1121, some w11348, some w881, some w1850, some w93, none, none,
  none, none, some w26534, some w12857, some w27128, none, none, none, none, none, none, none,
  none, some w2118, some w15084, none, none, none, none, none, none, none, none, none,
  some w2120, some w90, some w1947, some w11568, none, none, none, none, none, none, none, some w1552,
  some w28641, some w2452, none, none, none, none, none, none, none, none, some w1576, some w10322,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w9090, none, none, none,
  none, none, none, some w4554, none, none, none, none, none, none, none, none,
  none, some w5228
]
private def group7_pathWords14 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298341475105, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298341475090, 0, 0, 0, 0,
  663696523570, 728121033010, 0, 0, 0, 298341474835, 0, 0, 0,
  0, 663696523555, 728121032995, 0, 0, 0, 0, 375417090580, 435815068180,
  504266109460, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 655571895670, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157480, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637869705,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18646344481, 23463568161, 27238441761, 31516631841, 0,
  0, 0, 0, 0, 15711228946, 18646344466, 23463568146, 27238441746, 31516631826,
  36344959906, 41481032722, 45507564562, 0, 0, 0, 18646344211, 23463567891, 27238441491,
  31516631571, 36344959651, 41481032723, 45507564563, 0, 0, 0, 0, 23463604756,
  27238478356, 31516668436, 0, 0, 0, 0, 0, 0, 0,
  0, 27793760581, 31820292421, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32383308886, 36946711638, 40973243478, 43789866886, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 40973243479, 43789866631, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 43789866856,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 981881874, 0, 0, 0,
  0, 0, 0, 2826327058, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2826327059
]⟩

private def group7_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26835158581775, group7_pathWords14, 3, [1, 2, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group7_pathWords14.checked 26835158581775 = true from checked_of_cells (cells := group7_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, none, some w1111, none, some w1277, some w50, none, none, none, some w25,
  none, none, some w1556, none, some w1336, some w56, none, none, none, none, some w27, none,
  none, none, some w598, none, none, none, none, none, none, some w31, some w944, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w372, some w14, none, none, none,
  none, none, none, none, some w1518, some w399, some w15, some w1618, some w15076, some w913, some w1821, some w88,
  none, none, none, some w1642, some w111, some w2287, some w15075, some w881, some w1850, some w93, none, none,
  none, none, some w1919, some w82, some w1672, none, some w2449, some w1009, none, none, none, none,
  none, some w2118, some w15084, none, some w1057, none, none, none, none, none, none, none,
  some w2120, some w90, some w1947, none, none, none, none, none, none, none, none, some w2124,
  some w113, some w2452, none, none, none, none, none, none, none, none, some w1576, some w114,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w9090, none, none, none,
  none, none, none, some w4554, none, none, none, none, none, none, none, none,
  none, some w5228
]
private def group7_pathWords15 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 508217039410, 0,
  663696523570, 728121033010, 0, 0, 0, 298089816595, 0, 0, 508217039395,
  0, 663696523555, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630615841, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 15711228946, 18630615826, 23211909906, 27180702258, 31763565106,
  36344959906, 41481032722, 45507564562, 0, 0, 0, 18630615571, 23211909651, 27180702243,
  31763565091, 36344959651, 41481032723, 45507564563, 0, 0, 0, 0, 23211946516,
  27793175060, 31819706900, 0, 41374217812, 43790136916, 0, 0, 0, 0,
  0, 27793760581, 31820292421, 0, 41391589221, 0, 0, 0, 0,
  0, 0, 0, 32383308886, 36946711638, 40973243478, 0, 0, 0,
  0, 0, 0, 0, 0, 37096605031, 41391572327, 43789866631, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 981881874, 0, 0, 0,
  0, 0, 0, 2826327058, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2826327059
]⟩

private def group7_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26835160154639, group7_pathWords15, 3, [1, 2, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group7_pathWords15.checked 26835160154639 = true from checked_of_cells (cells := group7_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, none, none, none, some w765, some w13, none, none,
  none, some w2, none, none, none, none, some w764, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w633, none, none, none, none, none, none, none, none, some w66, some w1557, none,
  none, none, none, none, none, none, none, none, some w74, none, some w812, none,
  none, none, none, none, none, none, none, some w81, some w1329, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1897, some w2438, some w372, some w14, some w3830, some w275, some w526,
  some w80, some w1346, none, none, some w183, some w399, some w15, none, some w289, none, some w85, some w1367,
  none, none, none, some w1642, some w111, none, some w1158, none, none, none, none, none,
  none, none, some w2210, some w1571, some w9253, none, none, none, none, none, none, none,
  none, some w2496, some w18454, none, none, none, none, none, none, none, none, none,
  some w2540, some w174, some w2342, some w1793, none, none, none, none, none, none, none, some w2678,
  some w167, some w8591, none, none, none, none, none, none, none, none, some w1904, some w161,
  none, none, none, none, none, none, none, none, none, some w1998, none, none,
  none, none, none, none, none, none, none, none, none, some w17207, none, none,
  none, none, none, none, some w2430, some w10078, none, none, none, none, none, none,
  none, none, some w6860, some w11206, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4124
]
private def group7_pathWords16 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 0, 0, 0, 663696524065,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  508292636980, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 509115241285, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 655554200935, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11416261681, 14049315361, 18630615841, 23211909921, 27788589601, 31768290081, 36344969761,
  40926266145, 45221233441, 0, 0, 14049315234, 18630615826, 23211909906, 0, 31768290066,
  0, 40926266130, 45221233426, 0, 0, 0, 18630615571, 23211909651, 0,
  31768289811, 0, 0, 0, 0, 0, 0, 0, 23211942196,
  27256299828, 31768322356, 0, 0, 0, 0, 0, 0, 0,
  0, 27793691461, 31820223301, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32382202966, 36945605718, 40972137558, 43506751606, 0, 0,
  0, 0, 0, 0, 0, 37078910311, 41373877607, 43506751591, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877608, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751113, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 713446449, 0, 0, 0, 0, 0,
  0, 2556773153, 2825208609, 0, 0, 0, 0, 0, 0,
  0, 0, 2556773138, 2825208594, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719171977
]⟩

private def group7_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26835191611943, group7_pathWords16, 3, [0, 1, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group7_pathWords16.checked 26835191611943 = true from checked_of_cells (cells := group7_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, none, some w8028, some w1044, some w1277, some w50, none, none, none, some w7439,
  none, none, none, none, some w1336, some w56, none, none, none, none, some w27, some w344,
  none, none, some w7480, some w461, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1518, some w399, none, none, none, none, some w1821, some w88,
  none, none, none, some w7848, none, none, none, none, some w1850, some w93, none, none,
  none, none, none, none, none, none, some w8564, some w1746, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w9960, some w2799, none, none,
  none, none, some w398, some w4554, none, none, none, some w2800, none, none, none, none,
  some w611, some w5228, none, none, none, none, none, none, none, none, some w12638, some w3521,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w10080
]
private def group7_pathWords17 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 508217100850, 581519383090,
  663696523570, 728121033010, 0, 0, 0, 298089877795, 0, 0, 0,
  0, 663696523555, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 0, 623368500820, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15711228946, 18630615826, 0, 0, 0,
  0, 41481032722, 45507564562, 0, 0, 0, 18630617363, 0, 0,
  0, 0, 41481032723, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 38984513108, 43781748308, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 981951762, 1164413202, 0, 0,
  0, 0, 2557891602, 2826327058, 0, 0, 0, 1164413203, 0,
  0, 0, 0, 2557891603, 2826327059, 0, 0, 0, 0,
  0, 0, 0, 0, 2592564500, 2844222740, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826327065
]⟩

private def group7_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697920430671, group7_pathWords17, 2, [1, 2, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group7_pathWords17.checked 26697920430671 = true from checked_of_cells (cells := group7_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w845, some w8028, some w1044, some w1277, some w50, none, none, none, some w7439,
  none, none, none, none, some w1336, some w56, none, none, none, none, some w27, none,
  none, some w311, some w5627, some w461, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3140, some w130, some w372, some w14, none, none, none,
  none, none, none, none, some w1518, some w399, some w15, some w10138, some w2444, none, some w1821, some w88,
  none, none, none, some w7848, some w12827, some w3655, some w15077, some w7910, some w1850, some w93, none, none,
  none, none, some w1919, some w82, none, some w8563, some w928, some w1746, none, none, none, none,
  none, some w2118, some w86, some w958, some w13119, some w1203, none, none, none, none, none, none,
  some w2120, some w90, some w1947, none, none, none, none, none, none, none, none, some w2124,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2799, none, none,
  none, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w24797
]
private def group7_pathWords18 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434890119730, 508217100850, 581519383090,
  663696523570, 728121033010, 0, 0, 0, 298089877795, 0, 0, 0,
  0, 663696523555, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 655571908180, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9571886401, 15729124673, 18630615841, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 15711228946, 18630615826, 23211909906, 27180632626, 31763569202,
  0, 41481032722, 45507564562, 0, 0, 0, 18630617363, 23211970851, 27180632483,
  31763568803, 36344961443, 41481032723, 45507564563, 0, 0, 0, 0, 23211946516,
  27793175060, 0, 37096617556, 41391584852, 43781748308, 0, 0, 0, 0,
  0, 27793760581, 32373940549, 36946712421, 40973244261, 43790206821, 0, 0, 0,
  0, 0, 0, 32383308886, 36946711638, 40973243478, 0, 0, 0,
  0, 0, 0, 0, 0, 37096605031, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164413202, 0, 0,
  0, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2586932820
]⟩

private def group7_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697920463375, group7_pathWords18, 3, [1, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group7_pathWords18.checked 26697920463375 = true from checked_of_cells (cells := group7_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w84, none, none, none, none, none, none,
  some w26, some w2, some w30406, some w83, some w8028, some w1044, some w1277, some w50, none, none, none, some w7439,
  none, some w30568, none, none, some w1336, some w56, none, none, none, none, some w27, none,
  none, none, some w7480, some w461, none, none, none, none, none, some w31, none, some w694,
  some w9481, none, none, none, none, none, none, none, some w34, none, some w31763, some w3885,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1518, none, none, some w3390, none, none, some w1821, some w88,
  none, none, none, none, none, some w26724, none, none, some w1850, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1947, some w9379, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4532, none, none, some w312,
  none, none, some w398, some w4554, none, none, none, none, none, some w17355, none, none,
  some w611, some w5228, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165, some w12659, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w10080
]
private def group7_pathWords19 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 434991899425, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 371315018290, 434991899410, 508217100850, 581519383090,
  663696523570, 728121033010, 0, 0, 0, 298089877795, 0, 434991960355, 0,
  0, 663696523555, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 623368500820, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 655571896165, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 623368500310, 700643308630, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15711228946, 0, 0, 27186995986, 0,
  0, 41481032722, 45507564562, 0, 0, 0, 0, 0, 27186997523,
  0, 0, 41481032723, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 40973243478, 43781747798, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983069714, 0, 0, 1737073426,
  0, 0, 2557891602, 2826327058, 0, 0, 0, 0, 0,
  1699186963, 0, 0, 2557891603, 2826327059, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270, 2736887926, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826327065
]⟩

private def group7_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697920692751, group7_pathWords19, 2, [1, 2, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group7_pathWords19.checked 26697920692751 = true from checked_of_cells (cells := group7_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w30668, some w8028, some w1044, some w1277, some w50, none, none, none, some w7439,
  none, none, none, none, some w1336, some w56, none, none, none, none, some w27, some w782,
  none, none, some w7480, some w461, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, some w8724, none,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1518, some w399, none, none, none, none, some w1821, some w88,
  none, none, none, some w7848, none, none, none, none, some w1850, some w93, none, none,
  none, none, none, none, none, none, some w8564, some w1746, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w12457, some w7769, none, none,
  none, none, some w398, some w4554, none, none, none, some w2800, none, none, none, none,
  some w611, some w5228, none, none, none, none, none, none, none, none, some w24522, some w25088,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w10080
]
private def group7_pathWords20 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 443792591410, 508217100850, 581519383090,
  663696523570, 728121033010, 0, 0, 0, 298089877795, 0, 0, 0,
  0, 663696523555, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 623368500820, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 655571895670, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15711228946, 18630615826, 0, 0, 0,
  0, 41481032722, 45507564562, 0, 0, 0, 18630617363, 0, 0,
  0, 0, 41481032723, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 38984513108, 43781748308, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 981947410, 1165533970, 0, 0,
  0, 0, 2557891602, 2826327058, 0, 0, 0, 1164413203, 0,
  0, 0, 0, 2557891603, 2826327059, 0, 0, 0, 0,
  0, 0, 0, 0, 2436532052, 2736359252, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826327065
]⟩

private def group7_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697920954895, group7_pathWords20, 2, [1, 2, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group7_pathWords20.checked 26697920954895 = true from checked_of_cells (cells := group7_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w132, none, none, none, none, none,
  some w26, some w2, some w9418, none, some w131, some w1044, some w1277, some w50, none, none, none, some w7439,
  none, none, some w30920, none, some w1336, some w56, none, none, none, none, some w27, none,
  none, none, some w7480, some w461, none, none, none, none, none, some w31, none, none,
  some w650, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1030, some w3445, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3140, some w130, some w372, some w14, some w245, some w3277, none,
  none, none, none, none, some w1518, some w399, some w15, some w258, some w3276, none, some w1821, some w88,
  none, none, none, some w7848, some w12827, some w26733, some w27206, some w7910, some w1850, some w93, none, none,
  none, none, some w1919, some w82, none, none, some w8564, some w1746, none, none, none, none,
  none, some w2118, some w86, none, some w4814, some w1542, none, none, none, none, none, none,
  some w2120, some w90, some w1947, some w5581, none, none, none, none, none, none, none, some w2124,
  some w113, some w15389, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w398, some w4554, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w10080
]
private def group7_pathWords21 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 508224447265, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 371384752690, 0, 508224447250, 581519383090,
  663696523570, 728121033010, 0, 0, 0, 298089877795, 0, 0, 508224508195,
  0, 663696523555, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 623368500820, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 700643296615, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9571886401, 15729124673, 18630615841, 23211909921, 27188110113, 31764030241, 0,
  0, 0, 0, 0, 15711228946, 18630615826, 23211909906, 27188110098, 31764030226,
  0, 41481032722, 45507564562, 0, 0, 0, 18630617363, 23211970851, 27188171043,
  31764031763, 36344961443, 41481032723, 45507564563, 0, 0, 0, 0, 23211946516,
  27793175060, 0, 0, 38984513108, 43781748308, 0, 0, 0, 0,
  0, 27793760581, 32373940549, 0, 41390737253, 43789879141, 0, 0, 0,
  0, 0, 0, 32383308886, 36946711638, 40973243478, 43790206038, 0, 0,
  0, 0, 0, 0, 0, 37096605031, 41391572327, 43781735783, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2557891602, 2826327058, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826327065
]⟩

private def group7_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697937207823, group7_pathWords21, 3, [1, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group7_pathWords21.checked 26697937207823 = true from checked_of_cells (cells := group7_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, none, some w8028, some w1044, some w1277, some w50, none, none, none, some w7439,
  none, none, none, none, some w1336, some w56, none, none, none, none, some w27, none,
  none, none, some w7480, some w461, none, none, none, none, none, some w31, some w944, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1518, some w399, none, none, none, none, some w1821, some w88,
  none, none, none, some w7848, none, none, none, none, some w1850, some w93, none, none,
  none, none, none, none, none, none, some w8564, some w1746, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w9090, some w14486, none, none,
  none, none, some w398, some w4554, none, none, none, some w2800, none, none, none, none,
  some w611, some w5228, none, none, none, none, none, none, none, none, some w24521, some w25085,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w10080
]
private def group7_pathWords22 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 508217100850, 581519383090,
  663696523570, 728121033010, 0, 0, 0, 298089877795, 0, 0, 0,
  0, 663696523555, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 623368500820, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15711228946, 18630615826, 0, 0, 0,
  0, 41481032722, 45507564562, 0, 0, 0, 18630617363, 0, 0,
  0, 0, 41481032723, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 38984513108, 43781748308, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 981881874, 1164485394, 0, 0,
  0, 0, 2557891602, 2826327058, 0, 0, 0, 1164413203, 0,
  0, 0, 0, 2557891603, 2826327059, 0, 0, 0, 0,
  0, 0, 0, 0, 2436531796, 2736358996, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826327065
]⟩

private def group7_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697987539471, group7_pathWords22, 2, [1, 2, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group7_pathWords22.checked 26697987539471 = true from checked_of_cells (cells := group7_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w24, some w7436, some w30202, none, none, none, some w5904, some w765, some w13, none, none,
  none, none, none, none, none, some w5903, some w764, some w12, none, none, none, some w5315,
  none, none, none, none, none, none, none, none, none, none, some w7444, some w30746,
  none, none, none, none, none, none, none, none, none, some w7452, none, none,
  none, none, none, none, none, none, none, none, some w7466, some w1093, some w7482, none,
  none, none, none, none, none, none, none, some w81, some w1329, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1897, none, none, none, none, none, some w914,
  some w80, some w1346, none, none, none, none, none, none, none, some w988, some w85, some w1367,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, some w14454, none, none,
  none, none, none, some w250, some w2327, some w6080, none, none, none, none, none, none,
  none, some w1021, some w6067, some w14802, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6861, some w6864, none, none, none, none, none, none, none, none,
  none, some w17735
]
private def group7_pathWords23 : PathTable 10 := ⟨#[
  0, 182946518065, 224789105185, 289213614625, 0, 0, 0, 595245482785, 663696524065,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 595245482770,
  663696524050, 728121033490, 0, 0, 0, 298090799635, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371406283060, 444942390100,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444942390085, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 522008474710, 582406452310, 650857493590, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 655554200935, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11416261681, 0, 0, 0, 0, 0, 36899734305,
  40926266145, 45221233441, 0, 0, 0, 0, 0, 0, 0,
  36899734290, 40926266130, 45221233426, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 713516337, 0, 0, 0, 0, 0,
  2271560481, 2539995937, 2826326817, 0, 0, 0, 0, 0, 0,
  0, 2271560466, 2539995922, 2826326802, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586007160,
  2719176312, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719176313
]⟩

private def group7_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26577392911143, group7_pathWords23, 2, [0, 1, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group7_pathWords23.checked 26577392911143 = true from checked_of_cells (cells := group7_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w24, some w7436, some w13280, some w30317, none, none, some w5904, some w765, some w13, none, none,
  none, none, none, none, none, some w5903, some w764, some w12, none, none, none, some w5315,
  none, none, none, none, none, none, none, none, none, none, some w7444, none,
  some w31195, some w4412, some w31824, none, none, none, none, none, none, some w7452, none, none,
  none, none, none, none, none, none, none, none, some w7466, some w1093, some w7482, none,
  none, none, none, none, none, none, none, some w81, some w1329, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1897, none, none, none, none, none, some w914,
  some w80, some w1346, none, none, none, none, none, none, none, some w988, some w85, some w1367,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, some w5479, none, none,
  none, none, none, some w250, some w2327, some w244, none, none, none, none, none, none,
  none, some w1021, some w6067, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4319, some w1595, none, none, none, none, none, none, none, none,
  none, some w5224
]
private def group7_pathWords24 : PathTable 10 := ⟨#[
  0, 182946518065, 224789105185, 298090799665, 361691187745, 0, 0, 595245482785, 663696524065,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 595245482770,
  663696524050, 728121033490, 0, 0, 0, 298090799635, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371406283060, 0,
  522008475220, 582406452820, 650857494100, 0, 0, 0, 0, 0, 0,
  444942390085, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 522008474710, 582406452310, 650857493590, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 655554200935, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11416261681, 0, 0, 0, 0, 0, 36899734305,
  40926266145, 45221233441, 0, 0, 0, 0, 0, 0, 0,
  36899734290, 40926266130, 45221233426, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714634801, 0, 0, 0, 0, 0,
  2271560481, 2539995937, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 2271560466, 2539995922, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585867896,
  2721339000, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2721339001
]⟩

private def group7_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26577392914983, group7_pathWords24, 2, [0, 1, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group7_pathWords24.checked 26577392914983 = true from checked_of_cells (cells := group7_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w24, some w7436, some w13280, some w30327, none, none, some w5904, some w765, some w13, none, none,
  none, none, none, none, none, some w5903, some w764, some w12, none, none, none, some w5315,
  some w30326, none, none, none, none, none, none, none, none, none, some w7444, none,
  none, none, none, none, none, none, none, none, none, some w7452, some w31194, some w9453,
  some w31823, none, none, none, none, none, none, none, some w7466, some w1093, some w7482, none,
  none, none, none, none, none, none, none, some w81, some w1329, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w26392, none, none, some w914,
  some w80, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1848, some w28438, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2171, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w17299, none, none, some w250, some w2327, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2111, some w6412, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w7278
]
private def group7_pathWords25 : PathTable 10 := ⟨#[
  0, 182946518065, 224789105185, 298090799665, 362515309105, 0, 0, 595245482785, 663696524065,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 595245482770,
  663696524050, 728121033490, 0, 0, 0, 298090799635, 362515309075, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371406283060, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444942390085, 522008474725, 582406452325, 650857493605, 0, 0, 0, 0, 0,
  0, 0, 522008474710, 582406452310, 650857493590, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 655554200935, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 22657206817, 0, 0, 36899734305,
  40926266145, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 36400403269, 40678593349, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416071713, 0, 0,
  2271560481, 2539995937, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309100357, 2560758597, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586003064
]⟩

private def group7_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26577392919079, group7_pathWords25, 2, [0, 4, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group7_pathWords25.checked 26577392919079 = true from checked_of_cells (cells := group7_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w24, some w7436, some w13280, none, some w30571, none, some w5904, some w765, some w13, none, none,
  none, none, none, none, none, some w5903, some w764, some w12, none, none, none, some w5315,
  none, some w30570, none, none, none, none, none, none, none, none, some w7444, none,
  none, none, none, none, none, none, none, none, none, some w7452, none, some w967,
  some w9480, none, none, none, none, none, none, none, some w7466, some w1093, some w7482, none,
  none, none, none, none, none, none, none, some w81, some w1329, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1897, none, none, none, none, none, some w914,
  some w80, some w1346, none, none, none, none, none, none, none, some w988, some w85, some w1367,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, some w6834, none, none,
  none, none, none, some w250, some w2327, some w1944, none, none, none, none, none, none,
  none, some w1021, some w6067, some w4557, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4318, some w1595, none, none, none, none, none, none, none, none,
  none, some w5224
]
private def group7_pathWords26 : PathTable 10 := ⟨#[
  0, 182946518065, 224789105185, 298090799665, 0, 434992882225, 0, 595245482785, 663696524065,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 595245482770,
  663696524050, 728121033490, 0, 0, 0, 298090799635, 0, 434992882195, 0,
  0, 0, 0, 0, 0, 0, 0, 371406283060, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444942390085, 0, 591129692005, 655554201445, 0, 0, 0, 0, 0,
  0, 0, 522008474710, 582406452310, 650857493590, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 655554200935, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11416261681, 0, 0, 0, 0, 0, 36899734305,
  40926266145, 45221233441, 0, 0, 0, 0, 0, 0, 0,
  36899734290, 40926266130, 45221233426, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714634289, 0, 0, 0, 0, 0,
  2271560481, 2539995937, 2844214049, 0, 0, 0, 0, 0, 0,
  0, 2271560466, 2539995922, 2844214034, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585867384,
  2721339000, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2721339001
]⟩

private def group7_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26577393173031, group7_pathWords26, 2, [0, 1, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group7_pathWords26.checked 26577393173031 = true from checked_of_cells (cells := group7_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w24, some w7436, some w13280, none, none, none, some w5904, some w765, some w13, none, none,
  none, none, none, none, none, some w5903, some w764, some w12, none, none, none, some w5315,
  none, none, none, none, none, none, none, none, none, none, some w7444, some w30608,
  none, none, none, none, none, none, none, none, none, some w7452, none, none,
  none, none, none, none, none, none, none, none, some w7466, some w1093, some w7482, none,
  none, none, none, none, none, none, none, some w81, some w1329, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1897, none, none, none, none, none, some w914,
  some w80, some w1346, none, none, none, none, none, none, none, some w988, some w85, some w1367,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, some w12447, none, none,
  none, none, none, some w250, some w2327, some w12696, none, none, none, none, none, none,
  none, some w1021, some w6067, some w12695, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w8435, some w10056, none, none, none, none, none, none, none, none,
  none, some w12639
]
private def group7_pathWords27 : PathTable 10 := ⟨#[
  0, 182946518065, 224789105185, 298090799665, 0, 0, 0, 595245482785, 663696524065,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 595245482770,
  663696524050, 728121033490, 0, 0, 0, 298090799635, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371406283060, 435830792500,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444942390085, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 522008474710, 582406452310, 650857493590, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 655554200935, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11416261681, 0, 0, 0, 0, 0, 36899734305,
  40926266145, 45221233441, 0, 0, 0, 0, 0, 0, 0,
  36899734290, 40926266130, 45221233426, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 713511985, 0, 0, 0, 0, 0,
  2271560481, 2539995937, 2826257185, 0, 0, 0, 0, 0, 0,
  0, 2271560466, 2539995922, 2826257170, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586002808,
  2719171960, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719171961
]⟩

private def group7_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26577393435175, group7_pathWords27, 2, [0, 1, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group7_pathWords27.checked 26577393435175 = true from checked_of_cells (cells := group7_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w2510, none, none, none, none, none, none, none, none,
  some w26, some w2509, none, none, some w31201, some w8709, some w1277, some w50, none, none, none, none,
  none, none, some w31200, some w9470, some w1336, some w56, none, none, none, none, some w6977, none,
  none, none, none, none, none, none, none, none, none, some w6986, some w944, some w6996,
  some w31822, none, none, none, none, none, none, none, some w6995, some w1058, some w7483, none,
  none, none, none, none, none, none, none, some w39, some w1030, some w7012, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w6583, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w27470, some w15253, some w1821, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2124,
  some w113, none, none, none, none, none, none, none, none, none, some w1576, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2427, some w12563, some w24630, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24505, some w2871, none, none, none, none, none, none, none,
  none, none, some w12626
]
private def group7_pathWords28 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298090799905, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298090799890, 0, 0, 522516250930, 595245482290,
  663696523570, 728121033010, 0, 0, 0, 0, 0, 0, 522516250915,
  595245482275, 663696523555, 728121032995, 0, 0, 0, 0, 371406287380, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444942459205, 509115310405, 577566351685, 650295583045, 0, 0, 0, 0, 0,
  0, 0, 522009580630, 582407558230, 650858599510, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 700637866135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637866105,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 32657265682,
  37202842642, 41481032722, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 37096605031, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1988731666, 2256118546, 2540217106, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2318484839, 2586920295, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586920296
]⟩

private def group7_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26714898973199, group7_pathWords28, 2, [1, 6, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group7_pathWords28.checked 26714898973199 = true from checked_of_cells (cells := group7_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w2510, none, none, none, none, none, none, none, none,
  some w26, some w2509, none, some w30549, some w8028, some w8709, some w1277, some w50, none, none, none, some w7439,
  none, none, none, some w9470, some w1336, some w56, none, none, none, none, some w6977, none,
  none, some w31749, some w7480, some w461, none, none, none, none, none, some w6986, none, none,
  none, none, none, none, none, none, none, none, some w6995, some w1058, some w7483, none,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3140, some w130, some w372, some w9221, none, none, none,
  none, none, none, none, some w1518, some w399, some w9220, some w18269, some w2444, some w15253, some w1821, some w88,
  none, none, none, some w7848, some w12827, some w26686, some w15077, some w28235, some w1850, some w93, none, none,
  none, none, some w1919, some w26919, none, some w28210, some w8564, some w1746, none, none, none, none,
  none, some w2118, some w27458, some w1978, some w28439, some w1203, none, none, none, none, none, none,
  some w2120, some w90, some w1947, none, none, none, none, none, none, none, none, some w2124,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2799, none, none,
  none, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w24635
]
private def group7_pathWords29 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298090799905, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298090799890, 0, 434892147250, 508217100850, 595245482290,
  663696523570, 728121033010, 0, 0, 0, 298089877795, 0, 0, 0,
  595245482275, 663696523555, 728121032995, 0, 0, 0, 0, 371406287380, 0,
  0, 593546016340, 623368500820, 700643309140, 0, 0, 0, 0, 0,
  444942459205, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 522009580630, 582407558230, 650858599510, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9571886401, 15729124673, 18630615841, 23212892961, 0, 0, 0,
  0, 0, 0, 0, 15711228946, 18630615826, 23212892946, 27180763698, 31763569202,
  37202842642, 41481032722, 45507564562, 0, 0, 0, 18630617363, 23211970851, 27180759203,
  31763568803, 37202842643, 41481032723, 45507564563, 0, 0, 0, 0, 23211946516,
  27808903700, 0, 37096093268, 38984513108, 43781748308, 0, 0, 0, 0,
  0, 27793760581, 32625598789, 36400472389, 40678662469, 43790206821, 0, 0, 0,
  0, 0, 0, 32383308886, 36946711638, 40973243478, 0, 0, 0,
  0, 0, 0, 0, 0, 37096605031, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164413202, 0, 0,
  0, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2542416404
]⟩

private def group7_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26715100299791, group7_pathWords29, 3, [1, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group7_pathWords29.checked 26715100299791 = true from checked_of_cells (cells := group7_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w1488, some w1, some w1235, some w592, some w1262, none, none, some w765, some w13, none, none,
  none, some w1234, some w591, some w1261, none, none, some w764, some w12, none, none, none, none,
  some w195, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, some w2006, some w67, none, none, none, none, none, some w1471, none, none,
  none, none, none, none, none, none, none, none, some w1492, none, none, none,
  none, none, none, none, none, none, none, some w1493, some w11742, none, none, none,
  none, none, none, none, none, none, some w1530, none, none, none, none, none,
  none, none, none, none, none, some w1563, none, none, none, none, none, none,
  none, none, none, none, none, some w14863, some w505, some w14948, some w6451, some w1142, some w1976, some w290,
  some w80, some w1346, none, none, some w17, some w14947, some w6450, some w1128, some w1975, some w292, some w85, some w1367,
  none, none, none, none, some w3972, some w554, none, none, some w16, some w465, none, none,
  none, none, some w581, some w22, none, none, some w162, some w3071, none, none, none, none,
  none, some w18356, some w2445, none, none, none, none, none, none, none, none, none,
  some w18518, some w2602, some w15313, none, none, none, none, none, none, none, none, some w18776,
  some w2345, none, none, none, none, none, none, none, none, none, some w4376, some w2347,
  none, none, none, none, none, none, none, none, none, some w4621, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23609, none, none,
  none, none, some w17683, some w14802, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2432, some w9170,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w14784
]
private def group7_pathWords30 : PathTable 10 := ⟨#[
  0, 157463045425, 251665994785, 320385471265, 371390563105, 444690879265, 0, 0, 663696524065,
  728121033505, 0, 0, 0, 320385471250, 371390563090, 444690879250, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 663696519460, 728121028900, 0, 0, 0, 0, 0,
  444690866485, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517984097110, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591164159335, 655588668775, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662533527160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 704931784585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9840321841, 15711228961, 20006196001, 23211950881, 27793179425, 32374018849, 36344996641,
  40926266145, 45221233441, 0, 0, 15729124674, 20006195986, 23211950866, 27793179410, 32374018834,
  36344996626, 40926266130, 45221233426, 0, 0, 0, 0, 23211950611, 27793179155,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 0, 40926261540, 45221228836, 0, 0, 0, 0,
  0, 27793826101, 32374006069, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32384357206, 36947759958, 40974291798, 0, 0, 0,
  0, 0, 0, 0, 0, 37113378151, 41408345447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41408484984, 44058236536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44060469129, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1250387250, 0, 0,
  0, 0, 2560906002, 2826326802, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891364, 2826326820, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2754963337
]⟩

private def group7_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27247407809335, group7_pathWords30, 3, [1, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group7_pathWords30.checked 27247407809335 = true from checked_of_cells (cells := group7_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w1927, none, some w1752, some w19777, some w11, none, none,
  none, some w2, none, some w1926, none, some w1751, some w19776, none, none, none, none, none,
  some w195, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w2265,
  some w19775, none, none, none, none, none, none, none, some w5, none, some w1831, some w91,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w2250, some w18285, none, some w18779,
  some w3167, some w41, none, none, some w17, some w399, some w2331, some w18284, none, some w18778, some w3290, none,
  none, none, none, none, some w3972, some w554, none, none, some w16, some w465, none, none,
  none, none, some w581, some w22, none, none, none, none, none, none, none, none,
  none, some w720, some w21, some w18777, some w4008, some w189, none, none, none, none, none, none,
  some w763, some w23, some w181, some w3858, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, none, some w193, some w5507, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612, some w10079, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w11197
]
private def group7_pathWords31 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 435043201825, 0, 591167648545, 655592157985,
  728121033265, 0, 0, 0, 298089816850, 0, 435043201810, 0, 591167648530,
  655592157970, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591164159845, 655588669285, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 663693108310, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 22726341409, 27190129441, 0, 37116867361,
  41411834657, 45507564577, 0, 0, 15729124674, 18630615826, 22726341394, 27190129426, 0,
  37116867346, 41411834642, 0, 0, 0, 0, 0, 23211950611, 27793179155,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 37113378661, 41480819269, 45507351109, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40922850390, 45217817686, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  0, 2557891617, 2757128993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830, 2826118230, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2753640329
]⟩

private def group7_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27247407940119, group7_pathWords31, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group7_pathWords31.checked 27247407940119 = true from checked_of_cells (cells := group7_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w592, some w84, none, none, some w765, some w13, none, none,
  none, some w2, some w591, some w83, none, none, some w764, some w12, none, none, none, none,
  some w195, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  some w2919, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w6451, some w1142, none, some w290,
  some w80, some w1346, none, none, some w17, some w399, some w6450, some w1128, none, some w292, some w85, some w1367,
  none, none, none, none, some w3972, some w554, none, none, some w16, some w465, none, none,
  none, none, some w581, some w22, none, none, none, none, none, none, none, none,
  none, some w720, some w21, some w6141, some w896, none, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, some w1813, none, none,
  some w5207, none, none, none, some w11173, none, none, none, none, none, some w5484, none,
  none, none, some w14732, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2381
]
private def group7_pathWords32 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390563105, 434991899425, 0, 0, 663696524065,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 434991899410, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 655570913125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211950881, 27793179425, 0, 36344996641,
  40926266145, 45221233441, 0, 0, 15729124674, 18630615826, 23211950866, 27793179410, 0,
  36344996626, 40926266130, 45221233426, 0, 0, 0, 0, 23211950611, 27793179155,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 37095622501, 41390589797, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 611883569, 0, 0, 1450484513, 0, 0,
  0, 2592555809, 0, 0, 0, 0, 0, 1450484498, 0,
  0, 0, 2592555794, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2560823877
]⟩

private def group7_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27247408071223, group7_pathWords32, 3, [0, 1, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group7_pathWords32.checked 27247408071223 = true from checked_of_cells (cells := group7_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w592, some w5063, none, none, some w765, some w13, none, none,
  none, some w2, some w591, some w5062, none, none, some w764, some w12, none, none, none, none,
  some w195, some w2552, none, none, some w184, some w0, none, none, none, none, some w7, some w155,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w2918, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, none, some w372, some w6451, some w18291, none, none,
  none, none, none, none, none, some w399, some w6450, some w18290, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w581, some w4995, none, none, none, none, none, none, none, none,
  none, some w720, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w9956, none, some w7253,
  some w17335, some w17386, none, none, none, none, none, none, none, some w7769, some w17334, some w17385,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w23770, some w6394, none, none, none, none,
  none, none, none, none, none, some w7262
]
private def group7_pathWords33 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390563105, 435815072545, 0, 0, 663696524065,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 435815072530, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 0, 371390562835, 435815072275, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 655570912630, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 0, 18630615841, 23211950881, 27238482721, 0, 0,
  0, 0, 0, 0, 0, 18630615826, 23211950866, 27238482706, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211946276,
  27238478116, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793756741, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609716785, 0, 1165533985, 1468678945, 1737114401, 0,
  0, 0, 0, 0, 0, 0, 1165533970, 1468678930, 1737114386,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1468674340, 1737109796, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737110085
]⟩

private def group7_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27247408333367, group7_pathWords33, 2, [0, 1, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group7_pathWords33.checked 27247408333367 = true from checked_of_cells (cells := group7_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w1488, some w1, some w1235, some w415, some w1262, none, none, some w152, some w11, none, none,
  none, some w1234, none, some w1261, none, none, some w151, none, none, none, none, none,
  some w195, some w2552, none, none, some w184, some w0, none, none, none, none, some w7, some w155,
  none, none, some w2006, some w67, none, none, none, none, none, some w1471, none, none,
  none, none, none, none, none, none, none, none, some w1492, some w11724, some w31993, none,
  none, none, none, none, none, none, none, some w1493, some w11742, none, none, none,
  none, none, none, none, none, none, some w1530, none, none, none, none, none,
  none, none, none, none, none, some w1563, none, none, none, none, none, none,
  none, none, none, none, none, some w14863, none, some w14948, none, some w18358, none, none,
  some w3291, none, none, none, none, some w14947, none, some w18357, none, none, some w3853, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4995, none, none, some w162, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w15313, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23340, none, some w23603,
  none, some w4312, none, none, some w17684, none, none, none, none, some w23602, none, some w7259,
  none, none, some w17683, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6394, none, none, some w9150, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6415
]
private def group7_pathWords34 : PathTable 10 := ⟨#[
  0, 157463045425, 251665994785, 320385471265, 371390562865, 444690879265, 0, 0, 654820287265,
  728121033265, 0, 0, 0, 320385471250, 0, 444690879250, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 435815072275, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 663696519460, 728121028900, 0, 0, 0, 0, 0,
  444690866485, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517984097110, 591164159350, 655588668790, 0, 0, 0, 0,
  0, 0, 0, 0, 591164159335, 655588668775, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662533527160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 704931784585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9840321841, 0, 20006196001, 0, 27793838881, 0, 0,
  41481032481, 0, 0, 0, 0, 20006195986, 0, 27793838866, 0,
  0, 41481032466, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27238478116, 0, 0, 40926261540, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 40974291798, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 615019825, 0, 1250382625, 0, 1733600033, 0,
  0, 2560906017, 0, 0, 0, 0, 1250382610, 0, 1733600018,
  0, 0, 2560906002, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737109796, 0, 0, 2557817124, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2588021590
]⟩

private def group7_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27247408333591, group7_pathWords34, 2, [0, 1, 3, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group7_pathWords34.checked 27247408333591 = true from checked_of_cells (cells := group7_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w84, none, none, some w152, some w11, none, none,
  none, some w2, none, some w83, none, none, some w151, none, none, none, none, none,
  some w195, some w2552, none, none, some w184, some w0, none, none, none, none, some w7, some w155,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  some w2919, none, none, none, none, none, none, none, some w5, some w1560, some w13414, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w505, none, some w202, some w3150, none, none,
  some w4602, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w3972, some w26767, none, none, some w16, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w720, none, none, some w896, none, none, none, none, none, none, none,
  none, none, some w756, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14468, none,
  some w5207, some w4312, none, none, some w7805, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w23772, some w14560, none, none,
  some w11154, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w7262, none, none, some w2381, none, none, none,
  none, none, none, none, none, none, some w612
]
private def group7_pathWords35 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 434991899425, 0, 0, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 435815072275, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 655570913125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403670, 655570913110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15711228961, 0, 22675039009, 27186996001, 0, 0,
  40925176609, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 23211950611, 27238482451,
  0, 0, 40926265875, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793756741, 0, 0, 41390589797, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 981947425, 0, 1450484513, 1733600033, 0,
  0, 2557780769, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1468678675,
  1737114131, 0, 0, 2557821459, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737110085, 0, 0, 2560823877, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830
]⟩

private def group7_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27247408595479, group7_pathWords35, 2, [0, 2, 4, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group7_pathWords35.checked 27247408595479 = true from checked_of_cells (cells := group7_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, none, some w3870, none, some w152, some w11, none, none,
  none, some w2, none, none, none, none, some w151, none, none, none, none, none,
  some w195, none, some w2511, none, some w184, some w0, none, none, none, none, some w7, none,
  some w112, none, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w3059, some w275, some w290,
  some w959, some w41, none, none, some w17, some w399, some w15, some w3151, some w289, some w292, some w1201, none,
  none, none, none, none, some w3972, some w3391, some w18440, none, some w16, some w465, none, none,
  none, none, some w581, some w406, some w3663, none, none, none, none, none, none, none,
  none, some w720, some w21, none, none, none, none, none, none, none, none, none,
  some w763, some w23, some w756, some w1069, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4746, none,
  none, none, some w1814, none, some w7803, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6852, none,
  some w14729, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group7_pathWords36 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 0, 508292645425, 0, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 508292645395,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27788616481, 31768290081, 36344996641,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 27788616466, 31768290066,
  36344996626, 40926267954, 0, 0, 0, 0, 0, 23211950611, 27256308243,
  31768330771, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27256303908, 31768326436, 0, 0, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983061537, 0, 0, 0, 1985258273,
  0, 2555683617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2023375379, 0, 2592424467, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group7_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27247441363479, group7_pathWords36, 3, [0, 2, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group7_pathWords36.checked 27247441363479 = true from checked_of_cells (cells := group7_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w592, none, none, none, some w765, some w13, none, none,
  none, some w2, some w591, none, none, none, some w764, some w12, none, none, none, none,
  some w195, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w6451, some w1142, some w7885, some w290,
  some w80, some w1346, none, none, some w17, some w399, some w6450, some w1128, some w7348, some w292, some w85, some w1367,
  none, none, none, none, some w3972, some w554, some w5255, none, some w16, some w465, none, none,
  none, none, some w581, some w22, some w484, none, none, none, none, none, none, none,
  none, some w720, some w5256, none, none, none, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, some w9955, none, none,
  none, none, none, none, some w2430, none, none, none, none, none, none, none,
  none, none, some w6860
]
private def group7_pathWords37 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390563105, 0, 0, 0, 663696524065,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 0, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211950881, 27793179425, 31819711265, 36344996641,
  40926266145, 45221233441, 0, 0, 15729124674, 18630615826, 23211950866, 27793179410, 31819711250,
  36344996626, 40926266130, 45221233426, 0, 0, 0, 0, 23211950611, 27793179155,
  31819710995, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 31819706660, 0, 0, 0, 0, 0, 0, 0,
  0, 27793756741, 31820288581, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609651249, 0, 0, 0, 0, 0,
  0, 2556773153, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2556773138
]⟩

private def group7_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27247474917943, group7_pathWords37, 3, [0, 1, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group7_pathWords37.checked 27247474917943 = true from checked_of_cells (cells := group7_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w152, none, none, none,
  some w26, some w2, some w769, some w5610, none, none, some w151, some w50, none, none, none, some w6973,
  some w1010, some w5889, none, none, some w1336, some w56, none, none, none, none, some w27, some w344,
  none, none, some w8061, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1518, some w399, some w15, some w6460, none, none, none, none,
  none, none, none, some w5801, some w1598, some w6461, none, none, none, none, none, none,
  none, none, some w1919, some w82, none, none, none, none, none, none, none, none,
  none, some w400, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w9960, some w23604, some w6046, some w312,
  none, none, none, none, none, none, none, some w23605, some w23732, some w7784, none, none,
  none, none, none, none, none, none, some w17319, some w14559, none, none, none, none,
  none, none, none, none, none, some w23904
]
private def group7_pathWords38 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 444690878770, 0, 0,
  654820287250, 728121033010, 0, 0, 0, 320385470755, 371390562595, 444690878755, 0,
  0, 663696523555, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 0, 654820058020, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15711228946, 18630615826, 23211909906, 27793179922, 0,
  0, 0, 0, 0, 0, 0, 20024091923, 23211910163, 27793179923,
  0, 0, 0, 0, 0, 0, 0, 0, 23211946516,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175061, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 981951762, 1250387218, 1450746642, 1737073426,
  0, 0, 0, 0, 0, 0, 0, 1250387219, 1450746899,
  1737073683, 0, 0, 0, 0, 0, 0, 0, 0,
  1450746644, 1737110036, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737110037
]⟩

private def group7_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27247407809103, group7_pathWords38, 2, [1, 2, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group7_pathWords38.checked 27247407809103 = true from checked_of_cells (cells := group7_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w592, none, some w2361, none, some w765, some w13, none, none,
  none, none, some w591, none, some w2360, none, some w764, some w12, none, none, none, some w25,
  none, none, none, none, some w541, none, none, none, none, none, some w77, none,
  some w265, none, none, none, none, none, none, none, none, some w66, none, none,
  some w4860, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1329, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1897, some w2438, some w2881, some w6451, some w1142, some w27432, some w2983,
  some w80, some w1346, none, none, some w183, some w2880, some w6450, some w1128, some w27431, some w2982, some w85, some w1367,
  none, none, none, some w1642, some w111, none, none, some w957, some w2079, none, none, none,
  none, none, some w2210, some w168, some w11393, some w1143, some w13117, none, none, none, none, none,
  none, some w2496, some w169, some w7904, some w9345, none, none, none, none, none, none, none,
  some w2540, some w174, some w2342, none, none, none, none, none, none, none, none, some w2678,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w7789, none, some w7810, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w14703
]
private def group7_pathWords39 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 371390563105, 0, 517984314145, 0, 663696524065,
  728121033505, 0, 0, 0, 0, 371390563090, 0, 517984314130, 0,
  663696524050, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 654817962565, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 655554200935, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11416261681, 14049315361, 20024091425, 23211950881, 27793179425, 32384574241, 36947976993,
  40926266145, 45221233441, 0, 0, 14049315234, 20024091410, 23211950866, 27793179410, 32384574226,
  36947976978, 40926266130, 45221233426, 0, 0, 0, 18630615571, 23211909651, 0,
  0, 36344996371, 40926267939, 0, 0, 0, 0, 0, 23211942196,
  27793170740, 32382203476, 36945606228, 40972138068, 0, 0, 0, 0, 0,
  0, 27793691461, 32373871429, 36342671941, 40926128709, 0, 0, 0, 0,
  0, 0, 0, 32382202966, 36945605718, 40972137558, 0, 0, 0,
  0, 0, 0, 0, 0, 37078910311, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2023375649,
  0, 2588238625, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2560758631
]⟩

private def group7_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27109968859687, group7_pathWords39, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group7_pathWords39.checked 27109968859687 = true from checked_of_cells (cells := group7_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w152, none, none, none,
  some w26, some w2, some w769, some w6192, none, some w5621, some w151, some w50, none, none, none, none,
  some w1010, some w5608, none, some w5901, some w1336, some w56, none, none, none, none, some w27, none,
  none, some w311, some w5627, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w7003, none,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3140, some w130, some w372, some w14, none, none, some w290,
  some w2985, none, none, none, some w1518, some w399, some w15, some w7322, none, some w292, some w1821, some w88,
  none, none, none, none, some w1598, some w7865, none, some w7380, some w1850, some w93, none, none,
  none, none, some w1919, some w82, none, some w8563, some w928, none, none, none, none, none,
  none, some w2118, some w86, some w958, some w10268, none, none, none, none, none, none, none,
  some w2120, some w90, some w1947, none, none, none, none, none, none, none, none, some w2124,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w11047, none, none, some w312,
  none, none, some w398, none, none, none, none, none, none, some w7784, none, none,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165
]
private def group7_pathWords40 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 435043201330, 0, 591167648050,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562595, 435043201315, 0,
  591167648035, 663696523555, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 655571908180, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654733190230, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9571886401, 15729124673, 18630615841, 23211909921, 0, 0, 36344996641,
  40926267953, 0, 0, 0, 15711228946, 18630615826, 23211909906, 27190200082, 0,
  36344996626, 41481032722, 45507564562, 0, 0, 0, 0, 23211910163, 27190200083,
  0, 36947978003, 41481032723, 45507564563, 0, 0, 0, 0, 23211946516,
  27793175060, 0, 37096617556, 41391584852, 0, 0, 0, 0, 0,
  0, 27793760581, 32373940549, 36946712421, 40920824389, 0, 0, 0, 0,
  0, 0, 0, 32383308886, 36946711638, 40973243478, 0, 0, 0,
  0, 0, 0, 0, 0, 37096605031, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 977626898, 0, 0, 1737073426,
  0, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  1737073683, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270
]⟩

private def group7_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27247407841807, group7_pathWords40, 3, [1, 2, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group7_pathWords40.checked 27247407841807 = true from checked_of_cells (cells := group7_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, some w84, none, none, some w152, none, none, none,
  some w26, some w2, some w769, some w83, none, none, some w151, some w50, none, none, none, some w25,
  some w1010, some w322, none, none, some w541, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w694,
  some w9481, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w372, some w202, some w3150, none, some w290,
  some w3850, none, none, none, some w1518, some w399, some w203, some w3390, none, some w292, some w1821, some w88,
  none, none, none, some w1642, some w1120, some w10142, none, some w957, some w1850, some w93, none, none,
  none, none, some w1919, some w82, none, none, none, none, none, none, none, none,
  none, some w2118, some w86, some w18774, some w1948, none, none, none, none, none, none, none,
  some w2120, some w90, some w1947, none, none, none, none, none, none, none, none, some w2124,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4532, none, some w5484, none,
  none, none, some w10036, none, none, none, none, none, some w12494, none, none, none,
  some w17668, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w10047
]
private def group7_pathWords41 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 434991899425, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 434991899410, 0, 0,
  654820287250, 728121033010, 0, 0, 0, 298089816595, 371390562595, 434991899155, 0,
  0, 654820286995, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 655571896165, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630615841, 22675039009, 27186996001, 0, 36344996641,
  40926267937, 0, 0, 0, 15711228946, 18630615826, 22675038994, 27186995986, 0,
  36344996626, 41481032722, 45507564562, 0, 0, 0, 18630615571, 22675038739, 27186995731,
  0, 36344996371, 41481032723, 45507564563, 0, 0, 0, 0, 23211946516,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793760581, 32373940549, 37096605541, 41391572837, 0, 0, 0, 0,
  0, 0, 0, 32383308886, 36946711638, 40973243478, 0, 0, 0,
  0, 0, 0, 0, 0, 37096605031, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983069714, 0, 1450484498, 0,
  0, 0, 2557780754, 0, 0, 0, 0, 0, 1450484243,
  0, 0, 0, 2557780499, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2560827717
]⟩

private def group7_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27384847024655, group7_pathWords41, 3, [1, 2, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group7_pathWords41.checked 27384847024655 = true from checked_of_cells (cells := group7_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w592, some w84, none, none, some w765, some w13, none, none,
  none, some w2, some w591, some w83, none, none, some w764, some w12, none, none, none, some w25,
  none, some w322, none, none, some w541, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, none, some w967,
  some w9480, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1329, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1897, some w2438, some w372, some w6451, some w1142, none, some w290,
  some w80, some w1346, none, none, some w183, some w399, some w6450, some w1128, none, some w292, some w85, some w1367,
  none, none, none, some w1642, some w1120, some w10142, none, some w957, some w2079, none, none, none,
  none, none, some w2210, some w168, none, none, none, none, none, none, none, none,
  none, some w2496, some w169, some w13060, some w2299, none, none, none, none, none, none, none,
  some w2540, some w174, some w2342, none, none, none, none, none, none, none, none, some w2678,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, some w6834, none, none,
  some w5207, none, none, none, some w11173, none, none, none, none, none, some w5484, none,
  none, none, some w14732, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w6412
]
private def group7_pathWords42 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390563105, 434991899425, 0, 0, 663696524065,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 434991899410, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 591129692005, 655554201445, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 655554200935, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11416261681, 14049315361, 18630615841, 23211950881, 27793179425, 0, 36344996641,
  40926266145, 45221233441, 0, 0, 14049315234, 18630615826, 23211950866, 27793179410, 0,
  36344996626, 40926266130, 45221233426, 0, 0, 0, 18630615571, 22675038739, 27186995731,
  0, 36344996371, 40926267939, 0, 0, 0, 0, 0, 23211942196,
  27793170740, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793691461, 32373871429, 37078910821, 41373878117, 0, 0, 0, 0,
  0, 0, 0, 32382202966, 36945605718, 40972137558, 0, 0, 0,
  0, 0, 0, 0, 0, 37078910311, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714634289, 0, 0, 1450484513, 0, 0,
  0, 2592555809, 0, 0, 0, 0, 0, 1450484498, 0,
  0, 0, 2592555794, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2560758597
]⟩

private def group7_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27384847024679, group7_pathWords42, 3, [0, 1, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group7_pathWords42.checked 27384847024679 = true from checked_of_cells (cells := group7_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, some w152, none, none, none,
  some w26, some w2, some w769, some w8672, none, none, some w151, some w50, none, none, none, some w25,
  some w1010, some w9428, none, none, some w541, some w56, none, none, none, none, some w27, some w782,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, some w8724, none,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1518, some w399, some w15, some w303, none, none, none, none,
  none, none, none, some w1642, some w111, some w1121, none, none, none, none, none, none,
  none, none, some w1919, some w12857, none, none, none, none, none, none, none, none,
  none, some w2118, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w12457, some w7769, some w6046, some w7259,
  none, none, none, none, none, none, none, some w14490, some w14521, some w23877, none, none,
  none, none, none, none, none, none, some w23771, some w14559, none, none, none, none,
  none, none, none, none, none, some w23902
]
private def group7_pathWords43 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 435815072050, 0, 0,
  654820287250, 728121033010, 0, 0, 0, 298089816595, 371390562595, 435815072035, 0,
  0, 654820286995, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 655571895670, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15711228946, 18630615826, 23211909906, 27238441746, 0,
  0, 0, 0, 0, 0, 0, 18630615571, 23211909651, 27238441491,
  0, 0, 0, 0, 0, 0, 0, 0, 23211946516,
  27238478356, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793760581, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 981947410, 1165533970, 1450746642, 1733600018,
  0, 0, 0, 0, 0, 0, 0, 1165533715, 1450746387,
  1733599763, 0, 0, 0, 0, 0, 0, 0, 0,
  1468674580, 1737110036, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737105733
]⟩

private def group7_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27384847286799, group7_pathWords43, 2, [1, 2, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group7_pathWords43.checked 27384847286799 = true from checked_of_cells (cells := group7_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w592, some w5063, none, none, some w765, some w13, none, none,
  none, some w2, some w591, some w5062, none, none, some w764, some w12, none, none, none, some w25,
  none, none, none, none, some w541, none, none, none, none, none, some w77, some w1162,
  none, none, none, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1245, some w8068, none,
  none, none, none, none, none, none, none, some w81, some w1329, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1897, none, some w372, some w6451, some w18291, none, none,
  none, none, none, none, none, some w399, some w6450, some w18290, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w2210, some w12856, none, none, none, none, none, none, none, none,
  none, some w2496, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12447, none, some w7253,
  some w17335, some w17386, none, none, none, none, none, none, none, some w7769, some w17334, some w17385,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w23769, some w23901, none, none, none, none,
  none, none, none, none, none, some w12527
]
private def group7_pathWords44 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390563105, 435815072545, 0, 0, 663696524065,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 435815072530, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 655554200950, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 655554200935, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11416261681, 0, 18630615841, 23211950881, 27238482721, 0, 0,
  0, 0, 0, 0, 0, 18630615826, 23211950866, 27238482706, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211942196,
  27238474036, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793691461, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 713511985, 0, 1165533985, 1468678945, 1737114401, 0,
  0, 0, 0, 0, 0, 0, 1165533970, 1468678930, 1737114386,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1468670260, 1737105716, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737106245
]⟩

private def group7_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27384847286823, group7_pathWords44, 2, [0, 1, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group7_pathWords44.checked 27384847286823 = true from checked_of_cells (cells := group7_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w132, none, some w152, none, none, none,
  some w26, some w2, some w769, none, some w131, none, some w151, some w50, none, none, none, none,
  some w1010, none, none, none, some w1336, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  some w650, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3140, some w130, some w372, some w2805, some w245, some w3277, some w290,
  some w2985, none, none, none, some w1518, some w399, some w2884, some w258, some w3276, some w292, some w1821, some w88,
  none, none, none, none, some w1598, some w2288, none, none, some w1850, some w93, none, none,
  none, none, some w1919, some w82, none, none, none, none, none, none, none, none,
  none, some w2118, some w86, none, some w4814, some w1542, none, none, none, none, none, none,
  some w2120, some w90, some w1947, none, none, none, none, none, none, none, none, some w2124,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6046, none,
  none, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w10047
]
private def group7_pathWords45 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 508224447265, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 0, 508224447250, 0,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562595, 0, 0,
  0, 663696523555, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9571886401, 15729124673, 18630615841, 23211582241, 27188110113, 31764030241, 36344996641,
  40926267953, 0, 0, 0, 15711228946, 18630615826, 23211582226, 27188110098, 31764030226,
  36344996626, 41481032722, 45507564562, 0, 0, 0, 0, 23211910163, 27793178915,
  0, 0, 41481032723, 45507564563, 0, 0, 0, 0, 23211946516,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793760581, 32373940549, 0, 41390737253, 43789879141, 0, 0, 0,
  0, 0, 0, 32383308886, 36946711638, 40973243478, 0, 0, 0,
  0, 0, 0, 0, 0, 37096605031, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450746642, 0,
  0, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2560827717
]⟩

private def group7_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27247424586255, group7_pathWords45, 3, [1, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group7_pathWords45.checked 27247424586255 = true from checked_of_cells (cells := group7_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w592, none, some w8029, none, some w765, some w13, none, none,
  none, none, some w591, none, none, none, some w764, some w12, none, none, none, some w25,
  none, none, some w921, none, some w541, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, none, none,
  some w1910, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1329, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1897, some w2438, some w209, some w6451, some w1142, some w3061, some w7364,
  some w80, some w1346, none, none, some w183, none, some w6450, some w1128, none, none, some w85, some w1367,
  none, none, none, some w1642, some w11300, some w1373, some w27205, some w957, some w2079, none, none, none,
  none, none, some w2210, some w168, none, none, none, none, none, none, none, none,
  none, some w2496, some w169, none, some w4004, some w2451, none, none, none, none, none, none,
  some w2540, some w174, some w2342, none, none, none, none, none, none, none, none, some w2678,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2325, none, none, none, some w2163, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w6412
]
private def group7_pathWords46 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 371390563105, 0, 508224447025, 0, 663696524065,
  728121033505, 0, 0, 0, 0, 371390563090, 0, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 298089816595, 0, 0, 508224446995,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 661982054245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 655554200935, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11416261681, 14049315361, 18630613537, 23211950881, 27793179425, 31764027937, 36344996401,
  40926266145, 45221233441, 0, 0, 14049315234, 0, 23211950866, 27793179410, 0,
  0, 40926266130, 45221233426, 0, 0, 0, 18630615571, 23211581971, 27188109843,
  31764029971, 36344996371, 40926267939, 0, 0, 0, 0, 0, 23211942196,
  27793170740, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793691461, 32373871429, 0, 41376057189, 43506763621, 0, 0, 0,
  0, 0, 0, 32382202966, 36945605718, 40972137558, 0, 0, 0,
  0, 0, 0, 0, 0, 37078910311, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450722081, 0, 0,
  0, 2557891633, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2560758597
]⟩

private def group7_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27109985632807, group7_pathWords46, 3, [0, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group7_pathWords46.checked 27109985632807 = true from checked_of_cells (cells := group7_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w592, none, some w4848, none, some w765, some w13, none, none,
  none, none, some w591, none, some w4847, none, some w764, some w12, none, none, none, some w25,
  none, none, none, none, some w541, none, none, none, none, none, some w77, none,
  some w633, none, none, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w812, none,
  none, none, none, none, none, none, none, some w81, some w1329, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1897, some w2438, some w209, some w6451, some w5807, some w27221, some w7364,
  some w80, some w1346, none, none, some w183, none, some w6450, some w5806, some w27220, none, some w85, some w1367,
  none, none, none, some w1642, some w111, some w5810, some w1158, some w957, some w2079, none, none, none,
  none, none, some w2210, some w1571, some w9253, none, none, none, none, none, none, none,
  none, some w2496, some w169, none, none, none, none, none, none, none, none, none,
  some w2540, some w174, some w2342, some w1793, none, none, none, none, none, none, none, some w2678,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, some w6833, none, none,
  none, none, some w7789, none, some w7282, none, none, none, none, none, none, none,
  some w8408, none, some w12637, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2434
]
private def group7_pathWords47 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 371390563105, 0, 508292645665, 0, 663696524065,
  728121033505, 0, 0, 0, 0, 371390563090, 0, 508292645650, 0,
  663696524050, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  508292636980, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 655554200935, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11416261681, 14049315361, 18630613537, 23211950881, 27256308513, 31768331041, 36344996401,
  40926266145, 45221233441, 0, 0, 14049315234, 0, 23211950866, 27256308498, 31768331026,
  0, 40926266130, 45221233426, 0, 0, 0, 18630615571, 23211909651, 27788616211,
  31768289811, 36344996371, 40926267939, 0, 0, 0, 0, 0, 23211942196,
  27256299828, 31768322356, 0, 0, 0, 0, 0, 0, 0,
  0, 27793691461, 32373871429, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32382202966, 36945605718, 40972137558, 43506751606, 0, 0,
  0, 0, 0, 0, 0, 37078910311, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714626097, 0, 0, 0, 0, 2023375649,
  0, 2592424737, 0, 0, 0, 0, 0, 0, 0,
  2023375634, 0, 2592424722, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586002791
]⟩

private def group7_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27110002410023, group7_pathWords47, 3, [0, 1, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group7_pathWords47.checked 27110002410023 = true from checked_of_cells (cells := group7_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, some w152, none, none, none,
  some w26, some w2, some w769, none, none, none, some w151, some w50, none, none, none, some w25,
  some w1010, none, none, none, some w541, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w944, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w372, some w14, none, some w3399, some w290,
  some w3849, none, none, none, some w1518, some w399, some w15, some w2076, some w3664, some w292, some w3848, some w88,
  none, none, none, some w1642, some w111, some w2288, some w7350, some w957, some w7396, some w93, none, none,
  none, none, some w1919, some w82, some w1672, none, none, none, none, none, none, none,
  none, some w2118, some w15084, none, none, none, none, none, none, none, none, none,
  some w2120, some w90, some w1947, none, none, none, none, none, none, none, none, some w2124,
  some w113, some w2452, none, none, none, none, none, none, none, none, some w1576, some w114,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w9090, none, none, none,
  none, none, none, some w4554, none, none, none, none, none, none, none, none,
  none, some w5228
]
private def group7_pathWords48 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 0, 0, 0,
  654820287250, 728121033010, 0, 0, 0, 298089816595, 371390562595, 0, 0,
  0, 654820286995, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630615841, 23211909921, 0, 32318464801, 36344996641,
  40908399393, 0, 0, 0, 15711228946, 18630615826, 23211909906, 27793178930, 32318464786,
  36344996626, 40908399378, 45507564562, 0, 0, 0, 18630615571, 23211909651, 27793178915,
  32318464531, 36344996371, 40908399123, 45507564563, 0, 0, 0, 0, 23211946516,
  27793175060, 31819706900, 0, 0, 0, 0, 0, 0, 0,
  0, 27793760581, 31820292421, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32383308886, 36946711638, 40973243478, 0, 0, 0,
  0, 0, 0, 0, 0, 37096605031, 41391572327, 43789866631, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 981881874, 0, 0, 0,
  0, 0, 0, 2826327058, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2826327059
]⟩

private def group7_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27384913871375, group7_pathWords48, 3, [1, 2, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group7_pathWords48.checked 27384913871375 = true from checked_of_cells (cells := group7_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w592, none, none, none, some w765, some w13, none, none,
  none, some w2, some w591, none, none, none, some w764, some w12, none, none, none, some w25,
  none, none, none, none, some w541, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, some w1557, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1329, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1897, some w2438, some w372, some w6451, some w1142, some w7885, some w290,
  some w80, some w1346, none, none, some w183, some w399, some w6450, some w1128, some w7348, some w292, some w85, some w1367,
  none, none, none, some w1642, some w111, none, some w7350, some w957, some w7396, none, none, none,
  none, none, some w2210, some w168, some w2389, none, none, none, none, none, none, none,
  none, some w2496, some w18454, none, none, none, none, none, none, none, none, none,
  some w2540, some w174, some w2342, none, none, none, none, none, none, none, none, some w2678,
  some w167, some w2548, none, none, none, none, none, none, none, none, some w1904, some w161,
  none, none, none, none, none, none, none, none, none, some w1998, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17592, some w2434, none, none, none, none, none, none, none,
  none, none, some w10049
]
private def group7_pathWords49 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390563105, 0, 0, 0, 663696524065,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 0, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 509115241285, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 655554200935, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11416261681, 14049315361, 18630615841, 23211950881, 27793179425, 31819711265, 36344996641,
  40926266145, 45221233441, 0, 0, 14049315234, 18630615826, 23211950866, 27793179410, 31819711250,
  36344996626, 40926266130, 45221233426, 0, 0, 0, 18630615571, 23211909651, 0,
  32318464531, 36344996371, 40908399123, 0, 0, 0, 0, 0, 23211942196,
  27793170740, 31819702580, 0, 0, 0, 0, 0, 0, 0,
  0, 27793691461, 31820223301, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32382202966, 36945605718, 40972137558, 0, 0, 0,
  0, 0, 0, 0, 0, 37078910311, 41373877607, 43506751111, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877608, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751113, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2317567335, 2586002791, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586002792
]⟩

private def group7_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27384913871399, group7_pathWords49, 3, [6, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group7_pathWords49.checked 27384913871399 = true from checked_of_cells (cells := group7_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w152, none, none, none,
  some w26, some w2, some w769, none, some w30926, some w5078, some w151, some w50, none, none, none, some w7439,
  some w1010, none, some w30925, some w5077, some w1336, some w56, none, none, none, none, some w27, none,
  none, none, some w7480, some w461, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3140, some w130, some w372, some w14, none, none, some w290,
  some w2985, none, none, none, some w1518, some w399, some w15, some w2076, some w27209, some w292, some w1821, some w88,
  none, none, none, some w7848, some w1598, some w2288, some w27210, some w8536, some w1850, some w93, none, none,
  none, none, some w1919, some w82, none, none, some w8564, some w1746, none, none, none, none,
  none, some w2118, some w86, none, some w18788, some w1203, none, none, none, none, none, none,
  some w2120, some w90, some w1947, none, none, none, none, none, none, none, none, some w2124,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w611, some w5228, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w10080
]
private def group7_pathWords50 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 0, 508226474290, 581519970610,
  654820287250, 728121033010, 0, 0, 0, 298089877795, 371390562595, 0, 508226474275,
  581519970595, 663696523555, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 623368500820, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9571886401, 15729124673, 18630615841, 23211909921, 0, 0, 36344996641,
  40926267953, 0, 0, 0, 15711228946, 18630615826, 23211909906, 27793178930, 31764154642,
  36344996626, 41481032722, 45507564562, 0, 0, 0, 18630617363, 23211910163, 27793178915,
  31764154643, 36344998163, 41481032723, 45507564563, 0, 0, 0, 0, 23211946516,
  27793175060, 0, 0, 38984513108, 43781748308, 0, 0, 0, 0,
  0, 27793760581, 32373940549, 0, 38960531301, 43790206821, 0, 0, 0,
  0, 0, 0, 32383308886, 36946711638, 40973243478, 0, 0, 0,
  0, 0, 0, 0, 0, 37096605031, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2557891603, 2826327059, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826327065
]⟩

private def group7_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27247676244495, group7_pathWords50, 3, [2, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group7_pathWords50.checked 27247676244495 = true from checked_of_cells (cells := group7_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w100, none, none, some w460, some w11, none, none,
  some w26, some w2, some w285, some w477, none, none, some w1277, some w50, none, none, none, none,
  none, some w63, none, none, some w184, some w0, none, none, none, none, some w27, some w4637,
  none, none, some w9492, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w1601, some w281, some w9291,
  some w3291, some w141, none, none, some w1518, some w399, some w15, some w1600, some w851, some w8538, some w3853, some w142,
  none, none, none, none, none, some w2887, some w424, none, some w16, some w465, none, none,
  none, none, some w1919, some w26900, some w9278, some w997, some w684, some w19202, none, none, none, none,
  none, some w2118, some w86, none, none, none, none, none, none, none, none, none,
  some w2120, some w90, some w1947, none, none, none, none, none, none, none, none, some w2124,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1615
]
private def group7_pathWords51 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690813985, 0, 0, 663696523825,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 444690813970, 0, 0,
  663696523570, 728121033010, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558740, 444690936340,
  0, 0, 663696519700, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27793183521, 32373953569, 36345360961,
  41481032481, 45507564321, 0, 0, 15711228946, 18630615826, 23211909906, 27793183506, 32373953554,
  36345360706, 41481032466, 45507564306, 0, 0, 0, 0, 0, 27793900051,
  32374080019, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946516,
  27793895956, 32374075924, 36345360916, 40926261780, 45221229076, 0, 0, 0, 0,
  0, 27793760581, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32383308886, 36946711638, 40973243478, 0, 0, 0,
  0, 0, 0, 0, 0, 37096605031, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2557891346
]⟩

private def group7_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27797163623199, group7_pathWords51, 3, [1, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group7_pathWords51.checked 27797163623199 = true from checked_of_cells (cells := group7_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w120, none, none, some w765, some w13, none, none,
  none, some w2, none, some w119, none, none, some w764, some w12, none, none, none, none,
  none, some w63, none, none, some w184, some w0, none, none, none, none, some w7, some w852,
  none, none, some w2006, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w6909, some w1260, some w5828,
  some w80, some w1346, none, none, some w17, some w399, some w15, some w6908, some w1259, none, some w85, some w1367,
  none, none, none, none, none, some w2887, some w424, none, some w16, some w465, none, none,
  none, none, some w581, some w11338, some w2021, some w502, some w162, some w3071, none, none, none, none,
  none, some w720, some w21, none, none, none, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w12469,
  none, none, none, none, some w10048, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14704
]
private def group7_pathWords52 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690940705, 0, 0, 663696524065,
  728121033505, 0, 0, 0, 298089816850, 0, 444690940690, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 444690936100,
  0, 0, 663696519460, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27793900321, 32374080289, 36345361441,
  40926266145, 45221233441, 0, 0, 15729124674, 18630615826, 23211909906, 27793900306, 32374080274,
  0, 40926266130, 45221233426, 0, 0, 0, 0, 0, 27793900051,
  32374080019, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793895716, 32374075684, 36345360676, 40926261540, 45221228836, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413489, 0, 0, 0,
  0, 2560967457, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2560962852
]⟩

private def group7_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27797163623223, group7_pathWords52, 3, [0, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group7_pathWords52.checked 27797163623223 = true from checked_of_cells (cells := group7_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w983, some w2453, some w3, some w823, some w120, some w431, none, some w765, some w13, none, none,
  none, some w2, none, some w119, none, none, some w764, some w12, none, none, none, some w310,
  none, none, none, none, none, none, none, none, none, none, some w916, none,
  some w1011, none, some w15667, none, none, none, none, none, none, none, none, none,
  some w9490, some w154, none, none, none, none, none, none, some w251, none, none, none,
  none, none, none, none, none, none, none, some w403, some w31994, none, none, none,
  none, none, none, none, none, none, some w723, none, none, none, none, none,
  none, none, none, none, none, some w1330, none, none, none, none, none, none,
  none, none, none, none, none, some w25836, some w25945, some w372, some w14, some w6909, some w1260, some w1286,
  some w80, some w1346, none, none, some w14880, some w399, some w15, some w6908, some w1259, none, some w85, some w1367,
  none, none, none, some w14932, some w2667, none, some w12950, none, none, none, none, none,
  none, none, some w26589, none, some w27434, some w15240, some w28647, some w1196, none, none, none, none,
  none, none, some w3984, none, some w1182, some w11592, none, none, none, none, none, none,
  some w27433, some w13048, some w28646, none, none, none, none, none, none, none, none, some w28216,
  some w13150, none, none, none, none, none, none, none, none, none, some w18997, some w13201,
  none, none, none, none, none, none, none, none, none, some w19151, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17480, none, some w10048, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5783
]
private def group7_pathWords53 : PathTable 10 := ⟨#[
  0, 165232137265, 224858240545, 298089816865, 361760323105, 444690940705, 517983196705, 0, 663696524065,
  728121033505, 0, 0, 0, 298089816850, 0, 444690940690, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 299196965395, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 389104935220, 0,
  517985411380, 0, 654816918100, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 663696315205, 728120824645, 0, 0, 0, 0,
  0, 0, 517985284390, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591183155815, 655607665255, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662837470840, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 709794883465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10327053361, 14053570081, 18630615841, 23211909921, 27793900321, 32374080289, 36946859553,
  40926266145, 45221233441, 0, 0, 14053640034, 18630615826, 23211909906, 27793900306, 32374080274,
  0, 40926266130, 45221233426, 0, 0, 0, 18698691091, 24319058451, 0,
  32374088211, 0, 0, 0, 0, 0, 0, 0, 24301150516,
  0, 32385671476, 36949074228, 40975606068, 45507551540, 0, 0, 0, 0,
  0, 0, 32373936741, 0, 40926057285, 45221024581, 0, 0, 0,
  0, 0, 0, 32385544486, 36948947238, 40975479078, 0, 0, 0,
  0, 0, 0, 0, 0, 37132374631, 41427341927, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41427347064, 44362180216,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44362262409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2024096545,
  0, 2560967457, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2560823911
]⟩

private def group7_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27797163624999, group7_pathWords53, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group7_pathWords53.checked 27797163624999 = true from checked_of_cells (cells := group7_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w231, none, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w310,
  none, some w63, none, none, some w184, some w0, none, none, none, none, some w7, none,
  some w72, none, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w987, some w1466, some w7902,
  some w353, some w41, none, none, some w17, some w399, some w15, none, none, none, some w363, none,
  none, none, none, some w14932, some w2667, some w2887, some w424, none, some w16, some w465, none, none,
  none, none, some w581, some w22, some w3402, some w502, some w1325, none, none, none, none, none,
  none, some w720, some w21, none, some w6149, none, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w23563,
  none, none, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w3381
]
private def group7_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690940465, 0, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 299196965395, 0, 444690940435, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27793183777, 32374080049, 36341832241,
  40926290721, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 0,
  0, 40926290706, 0, 0, 0, 0, 18698691091, 24319058451, 27793900051,
  32374080019, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 32383247956, 36345360676, 40926290724, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 40926057381, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1168668193, 0, 0, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2586912340
]⟩

private def group7_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27797163624983, group7_pathWords54, 3, [0, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group7_pathWords54.checked 27797163624983 = true from checked_of_cells (cells := group7_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, none, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, some w184, some w0, none, none, none, none, some w7, some w155,
  none, none, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w2918, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w302, some w1466, none,
  some w353, some w41, none, none, some w17, some w399, some w15, some w303, none, none, some w363, none,
  none, none, none, some w522, none, some w2887, some w424, none, some w16, some w465, none, none,
  none, none, some w581, some w4995, some w352, some w502, some w4367, none, none, none, none, none,
  none, some w146, some w21, none, none, none, none, none, none, none, none, none,
  some w159, some w23, some w756, none, none, none, none, none, none, none, none, some w286,
  some w5033, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7253,
  none, some w6843, none, none, some w10038, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7260, none, none, some w24721, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w10046
]
private def group7_pathWords55 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 0, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 655570912630, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27238441761, 32374080049, 0,
  40926290721, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 27238441746, 0,
  0, 40926290706, 0, 0, 0, 0, 17807411619, 0, 27793900051,
  32374080019, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27238478116, 32373936724, 36345360676, 40925540644, 0, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 40973182039, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1165533985, 0, 1702404897, 0,
  0, 2557846305, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1733964068, 0, 0, 2557846308, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2560823894
]⟩

private def group7_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27797164147351, group7_pathWords55, 3, [0, 3, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group7_pathWords55.checked 27797164147351 = true from checked_of_cells (cells := group7_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, some w184, some w0, none, none, none, none, some w7, some w852,
  none, none, some w2006, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w2918, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w1601, some w281, none,
  some w3291, some w141, none, none, some w17, some w399, some w15, some w1600, none, none, some w3853, some w142,
  none, none, none, none, none, some w2887, some w424, none, some w16, some w465, none, none,
  none, none, some w581, some w11338, some w2021, some w502, some w162, some w3071, none, none, none, none,
  none, some w720, some w21, none, none, none, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w286,
  some w5033, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7253,
  none, none, none, none, some w772, some w6080, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w9150, some w14801,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4125
]
private def group7_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 444690936100,
  0, 0, 663696519460, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 655570912630, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27793183521, 32373953569, 0,
  41481032481, 45507564321, 0, 0, 15729124674, 18630615826, 23211909906, 27793183506, 0,
  0, 41481032466, 45507564306, 0, 0, 0, 0, 0, 27793900051,
  32374080019, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793895716, 32374075684, 36345360676, 40926261540, 45221228836, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 40973182039, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1165533985, 0, 0, 0,
  0, 2557891361, 2826326817, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557817124, 2826252580, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067913
]⟩

private def group7_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27797164147479, group7_pathWords56, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group7_pathWords56.checked 27797164147479 = true from checked_of_cells (cells := group7_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, some w143, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, some w184, some w0, none, none, none, none, some w7, some w109,
  none, none, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w987, some w1466, none,
  some w353, some w41, none, none, some w17, some w399, some w15, none, none, none, some w363, none,
  none, none, none, some w522, none, some w2887, some w424, none, some w16, some w465, none, none,
  none, none, some w581, some w22, some w352, some w502, some w1325, some w326, none, none, none, none,
  none, some w146, some w21, none, some w282, none, none, none, none, none, none, none,
  some w159, some w23, some w756, none, none, none, none, none, none, none, none, some w200,
  some w4003, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, none, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6073
]
private def group7_pathWords57 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 508218087985, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27793183777, 32374080049, 0,
  40926290721, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 0,
  0, 40926290706, 0, 0, 0, 0, 17807411619, 0, 27793900051,
  32374080019, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 32373936724, 36345360676, 40926290724, 43774408276, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40973182311, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 0, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2592564516
]⟩

private def group7_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27797167817367, group7_pathWords57, 3, [0, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group7_pathWords57.checked 27797167817367 = true from checked_of_cells (cells := group7_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, some w143, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, some w184, some w0, none, none, none, none, some w7, some w155,
  none, none, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w2918, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w302, some w1466, none,
  some w353, some w41, none, none, some w17, some w399, some w15, some w303, none, none, some w363, none,
  none, none, none, none, none, some w2887, some w424, none, some w16, some w465, none, none,
  none, none, some w581, some w4995, none, some w502, some w4367, some w326, none, none, none, none,
  none, some w720, some w21, none, some w282, none, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w286,
  some w5033, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6843, none, none, some w10038, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612
]
private def group7_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 508218087985, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 655570912630, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27238441761, 32374080049, 0,
  40926290721, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 27238441746, 0,
  0, 40926290706, 0, 0, 0, 0, 0, 0, 27793900051,
  32374080019, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27238478116, 0, 36345360676, 40925540644, 43774408276, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 40973182039, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1702404897, 0,
  0, 2557846305, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830
]⟩

private def group7_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27797168341527, group7_pathWords58, 3, [0, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group7_pathWords58.checked 27797168341527 = true from checked_of_cells (cells := group7_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, some w184, some w0, none, none, none, none, some w7, some w852,
  some w384, none, some w2006, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w690, none,
  none, none, none, none, none, none, none, some w6, some w1661, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w1601, some w4342, none,
  some w3291, some w141, none, none, some w17, some w399, some w15, some w1600, some w4785, none, some w3853, some w142,
  none, none, none, none, none, some w2887, some w424, none, some w16, some w465, none, none,
  none, none, some w581, some w11338, some w2021, some w502, some w162, some w3071, none, none, none, none,
  none, some w720, some w21, none, none, none, none, none, none, none, none, none,
  some w763, some w23, some w3682, some w192, none, none, none, none, none, none, none, some w927,
  some w170, some w5045, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w24165, none, some w14704, some w9170,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2113, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6422
]
private def group7_pathWords59 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 444690936100,
  508326064420, 0, 663696519460, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662836426870, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 663623976295, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27793183521, 31770379041, 0,
  41481032481, 45507564321, 0, 0, 15729124674, 18630615826, 23211909906, 27793183506, 31770379026,
  0, 41481032466, 45507564306, 0, 0, 0, 0, 0, 27793900051,
  32374080019, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793895716, 32374075684, 36345360676, 40926261540, 45221228836, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 41476498518, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 40853718375, 45148685671, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2024091940, 0, 2560962852, 2826326820, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553431399, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2772571017
]⟩

private def group7_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27797172011799, group7_pathWords59, 3, [3, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group7_pathWords59.checked 27797172011799 = true from checked_of_cells (cells := group7_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w120, some w440, none, some w765, some w13, none, none,
  none, some w2, none, some w119, none, none, some w764, some w12, none, none, none, none,
  none, some w63, none, none, some w184, some w0, none, none, none, none, some w7, none,
  some w112, none, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w6909, some w1260, some w5828,
  some w80, some w1346, none, none, some w17, some w399, some w15, some w6908, some w1259, none, some w85, some w1367,
  none, none, none, none, none, some w2887, some w424, none, some w16, some w465, none, none,
  none, none, some w581, some w3657, some w3663, some w502, some w1325, none, none, none, none, none,
  none, some w720, some w21, none, none, none, none, none, none, none, none, none,
  some w763, some w23, some w756, some w1069, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17480, none, some w7282, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group7_pathWords60 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690940705, 508292641825, 0, 663696524065,
  728121033505, 0, 0, 0, 298089816850, 0, 444690940690, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27793900321, 32374080289, 36345361441,
  40926266145, 45221233441, 0, 0, 15729124674, 18630615826, 23211909906, 27793900306, 32374080274,
  0, 40926266130, 45221233426, 0, 0, 0, 0, 0, 27793900051,
  32374080019, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27788980516, 31768326436, 36345360676, 40926290724, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2024096545,
  0, 2592424737, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group7_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27797197177399, group7_pathWords60, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group7_pathWords60.checked 27797197177399 = true from checked_of_cells (cells := group7_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, none, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, some w184, some w0, none, none, none, none, some w7, some w109,
  some w112, none, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w987, some w275, none,
  some w353, some w41, none, none, some w17, some w399, some w15, none, some w289, none, some w363, none,
  none, none, none, some w522, none, some w2887, some w424, none, some w16, some w465, none, none,
  none, none, some w581, some w3657, some w3663, some w502, some w1325, none, none, none, none, none,
  none, some w146, some w21, none, none, none, none, none, none, none, none, none,
  some w159, some w23, some w756, some w1069, none, none, none, none, none, none, none, some w200,
  some w4003, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12518, some w3807, none, some w7804, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w14609, none, some w10046, none, none, none, none, none,
  none, none, none, none, some w3263
]
private def group7_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 0, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  508292641060, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27793183777, 31768290081, 0,
  40926290721, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 31768290066,
  0, 40926290706, 0, 0, 0, 0, 17807411619, 0, 27793900051,
  32374080019, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27788980516, 31768326436, 36345360676, 40926290724, 0, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40973182038, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40973182311, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703555364, 1985622308, 0, 2556047652, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023952982, 0, 2560823894, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586912103
]⟩

private def group7_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27797197177495, group7_pathWords61, 3, [3, 5, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group7_pathWords61.checked 27797197177495 = true from checked_of_cells (cells := group7_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, some w184, some w0, none, none, none, none, some w7, some w852,
  some w112, none, some w2006, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w1601, some w275, none,
  some w3291, some w141, none, none, some w17, some w399, some w15, some w1600, some w289, none, some w3853, some w142,
  none, none, none, none, none, some w2887, some w424, none, some w16, some w465, none, none,
  none, none, some w581, some w11338, some w2021, some w502, some w162, some w3071, none, none, none, none,
  none, some w720, some w21, none, none, none, none, none, none, none, none, none,
  some w763, some w23, some w756, some w1069, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, none, none, none, some w772, some w6080, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17729, some w3382,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group7_pathWords62 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 444690936100,
  508292641060, 0, 663696519460, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27793183521, 31768290081, 0,
  41481032481, 45507564321, 0, 0, 15729124674, 18630615826, 23211909906, 27793183506, 31768290066,
  0, 41481032466, 45507564306, 0, 0, 0, 0, 0, 27793900051,
  32374080019, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793895716, 32374075684, 36345360676, 40926261540, 45221228836, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 0, 0,
  0, 2557891361, 2826326817, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2592420132, 2844078372, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group7_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27797197177623, group7_pathWords62, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group7_pathWords62.checked 27797197177623 = true from checked_of_cells (cells := group7_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, none, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, some w184, some w0, none, none, none, none, some w7, some w1378,
  some w112, none, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w2918, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w1971, some w275, none,
  some w353, some w41, none, none, some w17, some w399, some w15, some w2168, some w289, none, some w363, none,
  none, none, none, none, none, some w2887, some w424, none, some w16, some w465, none, none,
  none, none, some w581, some w3657, some w3663, some w502, some w4367, none, none, none, none, none,
  none, some w720, some w21, none, none, none, none, none, none, none, none, none,
  some w763, some w23, some w756, some w1069, none, none, none, none, none, none, none, some w286,
  some w5033, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7260, none, none, some w7804, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612
]
private def group7_pathWords63 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 0, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 443868131620,
  508292641060, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 655570912630, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27741758241, 31768290081, 0,
  40926290721, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 27741758226, 31768290066,
  0, 40926290706, 0, 0, 0, 0, 0, 0, 27793900051,
  32374080019, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27788980516, 31768326436, 36345360676, 40925540644, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 40973182039, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1733964068, 0, 0, 2556047652, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830
]⟩

private def group7_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27797197701655, group7_pathWords63, 3, [3, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group7_pathWords63.checked 27797197701655 = true from checked_of_cells (cells := group7_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch87 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group7_seed0, group7_seed1, group7_seed2, group7_seed3, group7_seed4, group7_seed5, group7_seed6, group7_seed7, group7_seed8, group7_seed9, group7_seed10, group7_seed11, group7_seed12, group7_seed13, group7_seed14, group7_seed15, group7_seed16, group7_seed17, group7_seed18, group7_seed19, group7_seed20, group7_seed21, group7_seed22, group7_seed23, group7_seed24, group7_seed25, group7_seed26, group7_seed27, group7_seed28, group7_seed29, group7_seed30, group7_seed31, group7_seed32, group7_seed33, group7_seed34, group7_seed35, group7_seed36, group7_seed37, group7_seed38, group7_seed39, group7_seed40, group7_seed41, group7_seed42, group7_seed43, group7_seed44, group7_seed45, group7_seed46, group7_seed47, group7_seed48, group7_seed49, group7_seed50, group7_seed51, group7_seed52, group7_seed53, group7_seed54, group7_seed55, group7_seed56, group7_seed57, group7_seed58, group7_seed59, group7_seed60, group7_seed61, group7_seed62, group7_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group8_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, some w143, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, some w184, some w0, none, none, none, none, some w7, none,
  some w112, none, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w987, some w275, none,
  some w353, some w41, none, none, some w17, some w399, some w15, none, some w289, none, some w363, none,
  none, none, none, none, none, some w2887, some w424, none, some w16, some w465, none, none,
  none, none, some w581, some w3657, some w3663, some w502, some w1325, some w326, none, none, none, none,
  none, some w720, some w21, none, some w282, none, none, none, none, none, none, none,
  some w763, some w23, some w756, some w1069, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, none, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w7804
]
private def group8_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 508218087985, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27793183777, 31768290081, 0,
  40926290721, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 31768290066,
  0, 40926290706, 0, 0, 0, 0, 0, 0, 27793900051,
  32374080019, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27788980516, 31768326436, 36345360676, 40926290724, 43774408276, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 0, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2556047652
]⟩

private def group8_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27797201371671, group8_pathWords0, 3, [0, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group8_pathWords0.checked 27797201371671 = true from checked_of_cells (cells := group8_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, some w3429, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, some w2690, none, some w184, some w0, none, none, none, none, some w7, some w109,
  some w1698, none, some w122, none, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w987, some w7886, none,
  some w353, some w41, none, none, some w17, some w399, some w15, none, none, none, some w363, none,
  none, none, none, some w522, none, some w2887, some w18455, none, some w16, some w465, none, none,
  none, none, some w581, some w22, some w3278, some w502, some w3543, none, none, none, none, none,
  none, some w146, some w1945, none, none, none, none, none, none, none, none, none,
  some w159, some w23, some w756, none, none, none, none, none, none, none, none, some w200,
  some w4003, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7767,
  none, none, some w6398, none, some w7275, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3807, none, some w10031, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w3263
]
private def group8_pathWords1 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 509115449905, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 509115449875,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  509115306580, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27793183777, 31819715617, 0,
  40926290721, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 0,
  0, 40926290706, 0, 0, 0, 0, 17807411619, 0, 27793900051,
  31820431891, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 32318828836, 36345360676, 40908763428, 0, 0, 0, 0, 0,
  0, 27793174821, 31819706661, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40973182311, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164485409, 0, 0, 2019926817,
  0, 2556797729, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1985622308, 0, 2556797732, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586912103
]⟩

private def group8_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27797230731927, group8_pathWords1, 3, [0, 3, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group8_pathWords1.checked 27797230731927 = true from checked_of_cells (cells := group8_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, some w3429, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, some w2690, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, some w122, none, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w987, some w7886, none,
  some w353, some w41, none, none, some w17, some w399, some w15, none, none, none, some w363, none,
  none, none, none, none, none, some w2887, some w18455, none, some w16, some w465, none, none,
  none, none, some w581, some w22, some w3278, some w502, some w3543, some w326, none, none, none, none,
  none, some w720, some w5256, none, some w282, none, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w927,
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
private def group8_pathWords2 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 509115449905, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 509115449875,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27793183777, 31819715617, 0,
  40926290721, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 0,
  0, 40926290706, 0, 0, 0, 0, 0, 0, 27793900051,
  31820431891, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 32318828836, 36345360676, 40908763428, 43774408276, 0, 0, 0, 0,
  0, 27793756741, 31820288581, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 43774137991, 0,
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

private def group8_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27797234926103, group8_pathWords2, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group8_pathWords2.checked 27797234926103 = true from checked_of_cells (cells := group8_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w788, none, none, some w1277, some w50, none, none, none, some w25,
  none, some w731, none, none, some w1336, some w56, none, none, none, none, some w27, some w344,
  none, none, some w550, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w372, some w14, none, none, none,
  some w353, none, none, none, some w1518, some w399, some w15, some w1343, some w1920, some w913, some w363, some w88,
  none, none, none, some w1642, some w111, some w1354, some w2169, some w881, some w1167, some w93, none, none,
  none, none, some w1919, some w82, some w895, some w997, some w3066, none, none, none, none, none,
  none, some w400, some w86, none, none, none, none, none, none, none, none, none,
  some w479, some w90, some w1947, none, none, none, none, none, none, none, none, some w662,
  some w11496, none, none, none, none, none, none, none, none, none, some w711, some w114,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14483, none, none, none, none,
  some w611, none, none, none, none, none, none, none, none, none, some w12638
]
private def group8_pathWords3 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 0, 0,
  663696523570, 728121033010, 0, 0, 0, 298089816595, 0, 444690940195, 0,
  0, 663696523555, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630615841, 23211909921, 0, 0, 0,
  40926290721, 0, 0, 0, 15711228946, 18630615826, 23211909906, 27793183762, 32374079794,
  36344959906, 40926290706, 45507564562, 0, 0, 0, 18630615571, 23211909651, 27793183763,
  32374079779, 36344959651, 40926290451, 45507564563, 0, 0, 0, 0, 23211946516,
  27793175060, 32373940564, 36345360916, 40926290452, 0, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 40973243478, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 40973243751, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413475, 0,
  0, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2592564500
]⟩

private def group8_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27934602576463, group8_pathWords3, 3, [2, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group8_pathWords3.checked 27934602576463 = true from checked_of_cells (cells := group8_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w120, none, none, some w765, some w13, none, none,
  none, some w2, none, some w119, none, none, some w764, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  none, none, some w428, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1329, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1897, some w2438, some w372, some w14, some w6909, some w1260, some w526,
  some w80, some w1346, none, none, some w183, some w399, some w15, some w6908, some w1259, none, some w85, some w1367,
  none, none, none, some w1642, some w111, none, none, none, some w1167, none, none, none,
  none, none, some w2210, some w168, some w1322, some w1584, some w2603, none, none, none, none, none,
  none, some w752, some w169, none, none, none, none, none, none, none, none, none,
  some w862, some w174, some w2342, none, none, none, none, none, none, none, none, some w1053,
  some w15310, none, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w8380,
  none, none, none, none, some w10048, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17732
]
private def group8_pathWords4 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690940705, 0, 0, 663696524065,
  728121033505, 0, 0, 0, 298089816850, 0, 444690940690, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  0, 0, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 655554200935, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11416261681, 14049315361, 18630615841, 23211909921, 27793900321, 32374080289, 36344969761,
  40926266145, 45221233441, 0, 0, 14049315234, 18630615826, 23211909906, 27793900306, 32374080274,
  0, 40926266130, 45221233426, 0, 0, 0, 18630615571, 23211909651, 0,
  0, 0, 40926290451, 0, 0, 0, 0, 0, 23211942196,
  27793170740, 32373871444, 36345356596, 40926290484, 0, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 40972137558, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 40972137831, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413473, 0, 0, 0,
  0, 2560967457, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2592564532
]⟩

private def group8_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27934602576679, group8_pathWords4, 3, [0, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group8_pathWords4.checked 27934602576679 = true from checked_of_cells (cells := group8_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w241, some w704, some w120, none, none, some w765, some w13, none, none,
  none, some w240, none, some w119, none, none, some w764, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w265, none, some w428, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1329, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1897, some w2438, some w14934, some w2492, some w6909, some w1260, some w15177,
  some w80, some w1346, none, none, some w183, some w14933, some w2491, some w6908, some w1259, none, some w85, some w1367,
  none, none, none, some w1642, some w111, none, none, none, some w1167, none, none, none,
  none, none, some w2210, some w168, some w11393, some w1584, some w2603, none, none, none, none, none,
  none, some w2496, some w169, none, some w13109, none, none, none, none, none, none, none,
  some w2540, some w174, some w2342, none, none, none, none, none, none, none, none, some w2678,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w23507,
  none, none, none, none, some w10048, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6069
]
private def group8_pathWords5 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 299196965665, 361691126305, 444690940705, 0, 0, 663696524065,
  728121033505, 0, 0, 0, 299196965650, 0, 444690940690, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 0, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 655554200935, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11416261681, 14049315361, 18698691361, 24319058721, 27793900321, 32374080289, 36342880801,
  40926266145, 45221233441, 0, 0, 14049315234, 18698691346, 24319058706, 27793900306, 32374080274,
  0, 40926266130, 45221233426, 0, 0, 0, 18630615571, 23211909651, 0,
  0, 0, 40926290451, 0, 0, 0, 0, 0, 23211942196,
  27793170740, 32382203476, 36345356596, 40926290484, 0, 0, 0, 0, 0,
  0, 27793691461, 32373871429, 0, 40926122661, 0, 0, 0, 0,
  0, 0, 0, 32382202966, 36945605718, 40972137558, 0, 0, 0,
  0, 0, 0, 0, 0, 37078910311, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1130859041, 0, 0, 0,
  0, 2560967457, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2585867860
]⟩

private def group8_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27659724673575, group8_pathWords5, 3, [0, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group8_pathWords5.checked 27659724673575 = true from checked_of_cells (cells := group8_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w788, none, none, some w1277, some w50, none, none, none, none,
  none, some w731, none, none, some w1336, some w56, none, none, none, none, some w27, none,
  none, some w311, some w550, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3140, some w130, some w372, some w14, none, none, none,
  some w353, none, none, none, some w1518, some w399, some w15, some w1343, some w1920, some w9328, some w363, some w88,
  none, none, none, some w8474, none, some w1354, some w2169, some w11454, some w1850, some w93, none, none,
  none, none, some w1919, some w82, none, some w997, some w3286, none, none, none, none, none,
  none, some w2118, some w86, some w958, some w13119, none, none, none, none, none, none, none,
  some w2120, some w90, some w1947, none, none, none, none, none, none, none, none, some w2124,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17272, none, none,
  none, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w24747
]
private def group8_pathWords6 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 0, 0,
  663696523570, 728121033010, 0, 0, 0, 0, 0, 444690940195, 0,
  0, 663696523555, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9571886401, 15729124673, 18630615841, 23211909921, 0, 0, 0,
  40926290721, 0, 0, 0, 15711228946, 18630615826, 23211909906, 27793183762, 32374079794,
  36949094706, 40926290706, 45507564562, 0, 0, 0, 18699809059, 0, 27793183763,
  32374079779, 36949094691, 41481032723, 45507564563, 0, 0, 0, 0, 23211946516,
  27793175060, 0, 36345360916, 40926290708, 0, 0, 0, 0, 0,
  0, 27793760581, 32373940549, 36946712421, 40973244261, 0, 0, 0, 0,
  0, 0, 0, 32383308886, 36946711638, 40973243478, 0, 0, 0,
  0, 0, 0, 0, 0, 37096605031, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1168738066, 0, 0,
  0, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2560976660
]⟩

private def group8_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27797163655695, group8_pathWords6, 3, [1, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group8_pathWords6.checked 27797163655695 = true from checked_of_cells (cells := group8_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, none, some w120, none, none, some w765, some w13, none, none,
  none, none, none, some w119, none, none, some w764, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  none, some w426, some w428, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1329, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1897, some w2438, some w2248, some w5523, some w6909, some w1260, some w2446,
  some w80, some w1346, none, none, some w183, some w2247, none, some w6908, some w1259, some w2543, some w85, some w1367,
  none, none, none, some w1642, some w111, none, none, none, some w1167, none, none, none,
  none, none, some w2210, some w168, none, some w1584, some w2603, none, none, none, none, none,
  none, some w2496, some w169, some w1218, some w13118, none, none, none, none, none, none, none,
  some w2540, some w174, some w2342, none, none, none, none, none, none, none, none, some w2678,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w23562,
  none, none, none, none, some w10048, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w24749
]
private def group8_pathWords7 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 444690940705, 0, 0, 663696524065,
  728121033505, 0, 0, 0, 0, 0, 444690940690, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591129704020, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 655554200935, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11416261681, 14049315361, 18699809569, 22606813729, 27793900321, 32374080289, 36949095201,
  40926266145, 45221233441, 0, 0, 14049315234, 18699809554, 0, 27793900306, 32374080274,
  36949095186, 40926266130, 45221233426, 0, 0, 0, 18630615571, 23211909651, 0,
  0, 0, 40926290451, 0, 0, 0, 0, 0, 23211942196,
  27793170740, 0, 36345356596, 40926290484, 0, 0, 0, 0, 0,
  0, 27793691461, 32373871429, 36945606501, 40972138341, 0, 0, 0, 0,
  0, 0, 0, 32382202966, 36945605718, 40972137558, 0, 0, 0,
  0, 0, 0, 0, 0, 37078910311, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1168667425, 0, 0, 0,
  0, 2560967457, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2560976692
]⟩

private def group8_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27659724800551, group8_pathWords7, 3, [0, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group8_pathWords7.checked 27659724800551 = true from checked_of_cells (cells := group8_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, none, some w120, none, some w809, some w765, some w13, none, none,
  none, none, none, some w119, none, some w808, some w764, some w12, none, none, none, some w25,
  none, some w322, none, none, none, none, none, none, none, none, some w77, none,
  none, none, some w428, none, none, none, none, none, none, some w66, none, some w967,
  some w9480, none, none, none, none, none, none, none, some w74, none, some w6212, none,
  none, none, none, none, none, none, none, some w81, some w1329, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1897, some w2438, some w209, some w12845, some w6909, some w1260, some w28219,
  some w80, some w1346, none, none, some w183, none, some w12844, some w6908, some w1259, some w28218, some w85, some w1367,
  none, none, none, some w1642, some w1120, some w10142, none, none, some w11483, none, none, none,
  none, none, some w2210, some w168, none, some w1584, some w2603, none, none, none, none, none,
  none, some w2496, some w169, some w13060, some w2299, none, none, none, none, none, none, none,
  some w2540, some w174, some w2342, none, none, none, none, none, none, none, none, some w2678,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2111, some w6412, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4318
]
private def group8_pathWords8 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 444690940705, 0, 591185527585, 663696524065,
  728121033505, 0, 0, 0, 0, 0, 444690940690, 0, 591185527570,
  663696524050, 728121033490, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 591129692005, 655554201445, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654784408150, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 655554200935, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11416261681, 14049315361, 18630613537, 24319050529, 27793900321, 32374080289, 37134746401,
  40926266145, 45221233441, 0, 0, 14049315234, 0, 24319050514, 27793900306, 32374080274,
  37134746386, 40926266130, 45221233426, 0, 0, 0, 18630615571, 22675038739, 27186995731,
  0, 0, 40924193299, 0, 0, 0, 0, 0, 23211942196,
  27793170740, 0, 36345356596, 40926290484, 0, 0, 0, 0, 0,
  0, 27793691461, 32373871429, 37078910821, 41373878117, 0, 0, 0, 0,
  0, 0, 0, 32382202966, 36945605718, 40972137558, 0, 0, 0,
  0, 0, 0, 0, 0, 37078910311, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309100357, 2560758597, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585867384
]⟩

private def group8_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27659724931623, group8_pathWords8, 3, [4, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group8_pathWords8.checked 27659724931623 = true from checked_of_cells (cells := group8_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w788, none, none, some w1277, some w50, none, none, none, some w25,
  none, some w731, none, none, some w1336, some w56, none, none, none, none, some w27, some w782,
  none, none, some w550, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, some w8724, none,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1518, some w399, none, some w303, none, none, some w363, none,
  none, none, none, some w1642, none, some w1121, none, none, some w1167, none, none, none,
  none, none, none, some w12857, none, none, some w9344, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1947, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w12457, some w7769, none, some w12515,
  none, none, some w12619, none, none, none, none, some w14490, none, some w17361, none, none,
  some w11155, none, none, none, none, none, none, some w23884, none, none, some w12618, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165
]
private def group8_pathWords9 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 0, 0,
  663696523570, 728121033010, 0, 0, 0, 298089816595, 0, 444690940195, 0,
  0, 663696523555, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 655571895670, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15711228946, 18630615826, 0, 27238441746, 0,
  0, 40926290706, 0, 0, 0, 0, 18630615571, 0, 27238441491,
  0, 0, 40926290451, 0, 0, 0, 0, 0, 0,
  27238478356, 0, 0, 40925540884, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 40973243478, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 981947410, 1165533970, 0, 1702404882,
  0, 0, 2557846290, 0, 0, 0, 0, 1165533715, 0,
  1702404627, 0, 0, 2557846035, 0, 0, 0, 0, 0,
  0, 1733964308, 0, 0, 2557846036, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270
]⟩

private def group8_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27934603100687, group8_pathWords9, 2, [1, 2, 3, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group8_pathWords9.checked 27934603100687 = true from checked_of_cells (cells := group8_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w120, none, none, some w765, some w13, none, none,
  none, some w2, none, some w119, none, none, some w764, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w1162,
  none, none, some w428, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1245, some w8068, none,
  none, none, none, none, none, none, none, some w81, some w1329, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1897, none, some w372, none, some w6909, none, none,
  some w80, none, none, none, none, some w399, none, some w6908, none, none, some w85, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w12856, none, none, some w8575, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w2342, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12447, none, some w7253,
  none, some w6843, none, none, some w2738, none, none, none, none, some w7769, none, some w12515,
  none, none, some w10037, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9986, none, none, some w24720, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1670
]
private def group8_pathWords10 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690940705, 0, 0, 663696524065,
  728121033505, 0, 0, 0, 298089816850, 0, 444690940690, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 0, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 655554200950, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 655554200935, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11416261681, 0, 18630615841, 0, 27793900321, 0, 0,
  40926266145, 0, 0, 0, 0, 18630615826, 0, 27793900306, 0,
  0, 40926266130, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27238474036, 0, 0, 40925536564, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 40972137558, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 713511985, 0, 1165533985, 0, 1702404897, 0,
  0, 2557821729, 0, 0, 0, 0, 1165533970, 0, 1702404882,
  0, 0, 2557821714, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1733959988, 0, 0, 2557846068, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2585867350
]⟩

private def group8_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27934603100711, group8_pathWords10, 2, [0, 1, 3, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group8_pathWords10.checked 27934603100711 = true from checked_of_cells (cells := group8_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w120, none, none, some w765, some w13, none, none,
  none, some w2, none, some w119, none, none, some w764, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w633, none, some w428, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w812, none,
  none, none, none, none, none, none, none, some w81, some w1329, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1897, some w2438, some w372, some w14, some w6909, some w1260, some w526,
  some w80, some w1346, none, none, some w183, some w399, some w15, some w6908, some w1259, none, some w85, some w1367,
  none, none, none, some w1642, some w111, none, some w1158, none, some w1167, none, none, none,
  none, none, some w2210, some w10154, some w9253, some w1584, some w2603, none, none, none, none, none,
  none, some w2496, some w169, none, none, none, none, none, none, none, none, none,
  some w2540, some w174, some w2342, some w1793, none, none, none, none, none, none, none, some w2678,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, none, none, none, some w7282, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w12610
]
private def group8_pathWords11 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690940705, 0, 0, 663696524065,
  728121033505, 0, 0, 0, 298089816850, 0, 444690940690, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  508292636980, 0, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 655554200935, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11416261681, 14049315361, 18630615841, 23211909921, 27793900321, 32374080289, 36344969761,
  40926266145, 45221233441, 0, 0, 14049315234, 18630615826, 23211909906, 27793900306, 32374080274,
  0, 40926266130, 45221233426, 0, 0, 0, 18630615571, 23211909651, 0,
  31768289811, 0, 40926290451, 0, 0, 0, 0, 0, 23211942196,
  27788976436, 31768322356, 36345356596, 40926290484, 0, 0, 0, 0, 0,
  0, 27793691461, 32373871429, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32382202966, 36945605718, 40972137558, 43506751606, 0, 0,
  0, 0, 0, 0, 0, 37078910311, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 0, 0,
  0, 2592424737, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2556043572
]⟩

private def group8_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27934636130855, group8_pathWords11, 3, [0, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group8_pathWords11.checked 27934636130855 = true from checked_of_cells (cells := group8_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w231, none, none, some w152, some w11, none, none,
  some w26, some w2, some w769, some w788, none, none, some w151, some w50, none, none, none, none,
  some w195, some w63, none, none, some w184, some w0, none, none, none, none, some w27, none,
  none, none, some w550, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w987, some w1466, some w290,
  some w353, some w41, none, none, some w1518, some w399, some w15, some w1343, some w1920, some w292, some w363, some w88,
  none, none, none, none, some w3972, some w2887, some w424, some w3840, some w16, some w465, none, none,
  none, none, some w1919, some w82, none, some w997, some w3286, none, none, none, none, none,
  none, some w2118, some w86, none, none, none, none, none, none, none, none, none,
  some w2120, some w90, some w1947, none, none, none, none, none, none, none, none, some w2124,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w23449, none, none, none,
  none, none, some w398, none, none, none, none, none, none, none, none, none,
  some w12624
]
private def group8_pathWords12 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 444690940465, 0, 0, 654820287265,
  728121033265, 0, 0, 251665994770, 298089816850, 371390562610, 444690940210, 0, 0,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562835, 444690940435, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27793183777, 32374080049, 36344996641,
  40926290721, 45507564577, 0, 0, 15711228946, 18630615826, 23211909906, 27793183762, 32374079794,
  36344996626, 40926290706, 45507564562, 0, 0, 0, 0, 23211950611, 27793900051,
  32374080019, 36345365011, 40926265875, 45221233171, 0, 0, 0, 0, 23211946516,
  27793175060, 0, 36345360916, 40926290708, 0, 0, 0, 0, 0,
  0, 27793760581, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32383308886, 36946711638, 40973243478, 0, 0, 0,
  0, 0, 0, 0, 0, 37096605031, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 981951810, 0, 0, 0,
  0, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2560967187
]⟩

private def group8_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨28346919436831, group8_pathWords12, 3, [1, 2, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group8_pathWords12.checked 28346919436831 = true from checked_of_cells (cells := group8_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w1488, some w1, some w1235, some w415, some w1262, none, none, some w152, some w11, none, none,
  none, some w1234, none, some w1261, none, none, some w151, none, none, none, none, none,
  some w195, some w63, none, none, some w184, some w0, none, none, none, none, some w7, some w852,
  none, none, some w2006, some w67, none, none, none, none, none, some w1471, none, none,
  none, none, none, none, none, none, none, none, some w1492, none, none, none,
  none, none, none, none, none, none, none, some w1493, some w11742, none, none, none,
  none, none, none, none, none, none, some w1530, none, none, none, none, none,
  none, none, none, none, none, some w1563, none, none, none, none, none, none,
  none, none, none, none, none, some w14863, some w505, some w14948, some w14, some w18358, some w1976, some w290,
  some w3291, some w141, none, none, some w17, some w14947, some w15, some w18357, some w1975, some w292, some w3853, some w142,
  none, none, none, none, some w3972, some w2887, some w424, some w3840, some w16, some w465, none, none,
  none, none, some w581, some w11338, some w2021, some w502, some w162, some w3071, none, none, none, none,
  none, some w18356, some w2445, none, none, none, none, none, none, none, none, none,
  some w18518, some w2602, some w15313, none, none, none, none, none, none, none, none, some w18776,
  some w2345, none, none, none, none, none, none, none, none, none, some w4376, some w2347,
  none, none, none, none, none, none, none, none, none, some w4621, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w23608,
  none, none, none, none, some w17684, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14704
]
private def group8_pathWords13 : PathTable 10 := ⟨#[
  0, 157463045425, 251665994785, 320385471265, 371390562865, 444690879265, 0, 0, 654820287265,
  728121033265, 0, 0, 0, 320385471250, 0, 444690879250, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 444690940435, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 444690936100,
  0, 0, 663696519460, 728121028900, 0, 0, 0, 0, 0,
  444690866485, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517984097110, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591164159335, 655588668775, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662533527160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 704931784585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9840321841, 15711228961, 20006196001, 23211909921, 27793838881, 32374018849, 36344996641,
  41481032481, 45507564321, 0, 0, 15729124674, 20006195986, 23211909906, 27793838866, 32374018834,
  36344996626, 41481032466, 45507564306, 0, 0, 0, 0, 23211950611, 27793900051,
  32374080019, 36345365011, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793895716, 32374075684, 36345360676, 40926261540, 45221228836, 0, 0, 0, 0,
  0, 27793826101, 32374006069, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32384357206, 36947759958, 40974291798, 0, 0, 0,
  0, 0, 0, 0, 0, 37113378151, 41408345447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41408484984, 44058236536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44060469129, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1250387249, 0, 0, 0,
  0, 2560906017, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2560962852
]⟩

private def group8_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨28346919437079, group8_pathWords13, 3, [0, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group8_pathWords13.checked 28346919437079 = true from checked_of_cells (cells := group8_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w231, none, none, some w152, some w11, none, none,
  none, some w2, none, none, none, none, some w151, none, none, none, none, none,
  some w195, some w63, none, none, some w184, some w0, none, none, none, none, some w7, some w155,
  none, none, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w2918, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w302, some w1466, some w290,
  some w4602, some w41, none, none, some w17, some w399, some w15, some w303, none, some w292, some w5030, none,
  none, none, none, none, some w3972, some w2887, some w424, some w3840, some w16, some w465, none, none,
  none, none, some w581, some w4995, none, some w502, some w4367, none, none, none, none, none,
  none, some w720, some w21, none, none, none, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w286,
  some w5033, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4312, none, none, some w10038, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612
]
private def group8_pathWords14 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 444690940465, 0, 0, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 444690940435, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 655570912630, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27238441761, 32374080049, 36344996641,
  40925176609, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 27238441746, 0,
  36344996626, 40925176594, 0, 0, 0, 0, 0, 23211950611, 27793900051,
  32374080019, 36345365011, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27238478116, 0, 36345360676, 40925540644, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 40973182039, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1733600033, 0,
  0, 2557846305, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830
]⟩

private def group8_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨28346919961111, group8_pathWords14, 3, [0, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group8_pathWords14.checked 28346919961111 = true from checked_of_cells (cells := group8_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w390, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, some w184, some w0, none, none, none, none, some w7, some w109,
  some w72, none, some w1801, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, none, some w749, some w1523,
  some w959, some w41, none, none, some w17, some w399, some w15, none, none, none, none, none,
  none, none, none, some w1994, some w319, none, some w3064, some w512, some w16, some w465, none, none,
  none, none, some w581, some w22, some w352, some w6132, some w639, none, none, none, none, none,
  none, some w146, some w21, some w618, some w2215, none, none, none, none, none, none, none,
  some w159, some w23, some w756, none, none, none, none, none, none, none, none, some w200,
  some w4003, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w12462,
  some w2869, none, none, none, some w1759, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4963, none, none, none, some w4123, none,
  none, none, none, none, none, none, none, none, some w8433
]
private def group8_pathWords15 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517986402865, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 0, 654825427540, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 0, 32374150177, 36950065713,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18562386339, 22588918179, 0,
  32386662931, 36950065683, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 32373936724, 36350136916, 40926589220, 0, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36350136901, 40926589221, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40973182311, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1114081841, 1450746657, 0, 0,
  0, 2557911841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450746660, 0, 0, 0, 2557911844, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557911845
]⟩

private def group8_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨28896675252887, group8_pathWords15, 3, [0, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group8_pathWords15.checked 28896675252887 = true from checked_of_cells (cells := group8_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, some w184, some w0, none, none, none, none, some w7, some w109,
  some w8042, none, some w6578, some w801, none, none, none, none, none, some w4, some w1456, none,
  some w1531, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, none, some w2498, some w188,
  some w2816, some w41, none, none, some w17, some w399, some w15, none, some w254, none, none, none,
  none, none, none, some w522, none, none, some w3064, some w512, some w16, some w465, none, none,
  none, none, some w581, some w22, some w2022, some w10248, some w2152, some w165, none, none, none, none,
  none, some w146, some w7896, some w2447, some w6951, some w897, none, none, none, none, none, none,
  some w159, some w23, some w756, none, none, none, none, none, none, none, none, some w200,
  some w4003, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w24167, none, some w1442, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w3263
]
private def group8_pathWords16 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517986259540, 0, 663696380500, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 517986259525, 0, 663696380485, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 0, 32383587361, 36946990113,
  40973521953, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 32373957954,
  0, 0, 0, 0, 0, 0, 17807411619, 0, 0,
  32386662931, 36950065683, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 32374141220, 36949922388, 41481023780, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32374141221, 36949922373, 41481023781, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40973182311, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2024157476, 0, 2557882660, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586912103
]⟩

private def group8_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨28896675254935, group8_pathWords16, 3, [3, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group8_pathWords16.checked 28896675254935 = true from checked_of_cells (cells := group8_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w59, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, some w184, some w0, none, none, none, none, some w7, none,
  some w72, none, none, none, none, none, none, none, none, some w4, some w1456, none,
  some w1531, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, none, some w2498, some w188,
  some w2816, some w41, none, none, some w17, some w399, some w15, none, some w254, none, none, none,
  none, none, none, none, some w319, none, some w3064, some w512, some w16, some w465, none, none,
  none, none, some w581, some w22, some w2022, some w266, some w2152, some w165, none, none, none, none,
  none, some w720, some w10196, some w2447, some w160, some w2348, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2869, none, none, none, some w2960, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4975, some w11207, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group8_pathWords17 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983327265, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517986259525, 0, 663696380485, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 0, 32383587361, 36946990113,
  40973521953, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 32373957954,
  0, 0, 0, 0, 0, 0, 0, 22588918179, 0,
  32386662931, 36950065683, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 32374141220, 36946650708, 41481023780, 45507555620, 0, 0, 0, 0,
  0, 27793756741, 32386519621, 36949922373, 40926122565, 45221089861, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450746657, 0, 0,
  0, 2592564001, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2590184005, 2826318405, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group8_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨28896675256855, group8_pathWords17, 3, [0, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group8_pathWords17.checked 28896675256855 = true from checked_of_cells (cells := group8_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w1452, some w1, some w3, some w137, none, some w390, none, some w460, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, some w184, some w0, none, none, none, none, some w7, some w109,
  some w1699, none, some w1801, none, none, none, none, none, none, some w4, some w211, none,
  some w263, none, none, none, none, none, none, none, some w1454, none, none, none,
  none, none, none, none, none, none, none, some w1529, some w8069, none, none, none,
  none, none, none, none, none, none, some w1512, none, none, none, none, none,
  none, none, none, none, none, some w1532, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w372, some w3971, none, some w749, none,
  some w959, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w581, none, some w352, none, some w639, none, none, none, none, none,
  none, none, some w21, none, some w2215, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3677, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9098,
  some w2869, none, some w10011, none, some w1759, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4963, none, some w515, none, some w4123, none,
  none, none, none, none, none, none, some w2282, none, some w8433, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w3959
]
private def group8_pathWords18 : PathTable 10 := ⟨#[
  0, 160096098865, 251665994785, 298089816865, 362514326305, 0, 517986402865, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987620, 0, 654825427540, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146407015, 655570916455, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249490040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700387190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630615841, 22657147681, 0, 32374150177, 0,
  41481032737, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211946276,
  0, 32373936724, 0, 40926589220, 0, 0, 0, 0, 0,
  0, 0, 32373936709, 0, 40926589221, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40973182055, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1182311201, 1450746657, 0, 2024166433,
  0, 2557911841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450746660, 0, 2023371044, 0, 2557911844, 0, 0, 0, 0,
  0, 0, 0, 2023371045, 0, 2557911845, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586911847
]⟩

private def group8_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨28896675259031, group8_pathWords18, 2, [0, 3, 4, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group8_pathWords18.checked 28896675259031 = true from checked_of_cells (cells := group8_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w59, none, some w460, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w1456, none,
  some w1531, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w3971, none, some w2498, some w188,
  some w2816, some w41, none, none, some w17, some w399, some w5524, none, some w254, none, none, none,
  none, none, none, none, none, none, some w3064, some w512, some w16, some w465, none, none,
  none, none, some w581, some w22, some w2022, none, some w2152, some w165, none, none, none, none,
  none, some w720, some w10196, some w2447, some w160, some w2348, none, none, none, none, none, none,
  some w321, some w23, some w756, none, none, none, none, none, none, none, none, some w376,
  some w3677, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2869, none, some w6057, none, some w2960, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2066, none, some w4975, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w3959
]
private def group8_pathWords19 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983327265, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517986259525, 0, 663696380485, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 22657147681, 0, 32383587361, 36946990113,
  40973521953, 45507564577, 0, 0, 15729124674, 18630615826, 22657147666, 0, 32373957954,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  32386662931, 36950065683, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 32374141220, 0, 41481023780, 45507555620, 0, 0, 0, 0,
  0, 27793756741, 32386519621, 36949922373, 40926122565, 45221089861, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 40973182055, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450746657, 0, 2023383841,
  0, 2592564001, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990398533, 0, 2590184005, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586911847
]⟩

private def group8_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨28896675262999, group8_pathWords19, 3, [0, 4, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group8_pathWords19.checked 28896675262999 = true from checked_of_cells (cells := group8_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, some w390, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w2155,
  none, none, some w205, none, some w184, some w0, none, none, none, none, some w7, some w109,
  none, some w97, some w1801, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w4334, some w749, some w1523,
  some w959, some w41, none, none, some w17, some w399, some w15, none, none, none, none, none,
  none, none, none, some w14916, some w3653, some w277, some w3064, some w512, some w16, some w465, none, none,
  none, none, some w581, some w22, some w352, some w6132, some w639, none, none, none, none, none,
  none, some w146, some w21, some w618, some w2215, none, none, none, none, none, none, none,
  some w159, some w23, some w756, none, none, none, none, none, none, none, none, some w200,
  some w4003, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w17260,
  none, none, none, none, some w1759, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4123
]
private def group8_pathWords20 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 517986402865, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298141118995, 0, 0, 517986402835,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146415700, 654825427540, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27181681201, 32374150177, 36950065713,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18633749011, 23263212051, 27181681059,
  32386662931, 36950065683, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 32373936724, 36350136916, 40926589220, 0, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36350136901, 40926589221, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40973182311, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164609313, 0, 0, 0,
  0, 2557911841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557911844
]⟩

private def group8_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨28896675316375, group8_pathWords20, 3, [0, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group8_pathWords20.checked 28896675316375 = true from checked_of_cells (cells := group8_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w182, some w390, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w2155,
  none, none, some w205, none, some w184, some w0, none, none, none, none, some w7, none,
  some w72, some w97, some w2463, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w505, some w372, none, none, some w749, none,
  some w959, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w14916, none, none, some w3064, none, some w16, none, none, none,
  none, none, none, none, some w3402, none, some w639, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w35, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2655, some w17260,
  none, none, some w10011, none, some w1759, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w23538, none, none, some w12557, none,
  some w2872, none, none, none, none, none, none, none, some w515, none, some w4123, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w24751
]
private def group8_pathWords21 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 517986402865, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298141118995, 0, 0, 517986402835,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 655570925140, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15711228961, 18630615841, 0, 0, 32374150177, 0,
  41481032737, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 18633749011, 0, 0,
  32386662931, 0, 40926265875, 0, 0, 0, 0, 0, 0,
  0, 32383247956, 0, 40926589220, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983070241, 1164609313, 0, 0, 2024166433,
  0, 2557911841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164609315, 0,
  0, 2023383571, 0, 2590327315, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 0, 2557911844, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2561037351
]⟩

private def group8_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨28896675318295, group8_pathWords21, 2, [0, 2, 3, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group8_pathWords21.checked 28896675318295 = true from checked_of_cells (cells := group8_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w2904, some w1, some w1776, none, none, some w59, some w107, some w7497, some w1046, none, none,
  none, some w1775, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, some w184, some w0, none, none, none, none, some w2995, none,
  none, none, none, none, none, none, none, none, none, some w2998, some w1456, some w3088,
  some w1531, some w18, none, none, none, none, none, none, some w5, none, some w1831, some w91,
  none, none, none, none, none, none, none, some w2916, some w13416, none, none, none,
  none, none, none, none, none, none, some w2923, none, none, none, none, none,
  none, none, none, none, none, some w2927, none, none, none, none, none, none,
  none, none, none, none, none, some w17971, some w505, some w14918, some w2441, none, some w2498, some w188,
  some w1483, some w11591, none, none, some w17, some w14917, some w2594, none, some w254, some w246, some w13160, some w1695,
  none, none, none, none, none, none, some w3064, some w512, some w16, some w465, none, none,
  none, none, some w18218, some w4579, some w2022, some w4798, some w2152, some w165, none, none, none, none,
  none, some w18389, some w10196, some w2447, some w160, some w2348, none, none, none, none, none, none,
  some w763, some w23, some w181, some w3858, none, none, none, none, none, none, none, some w18781,
  some w4377, none, none, none, none, none, none, none, none, none, some w6161, some w4179,
  none, none, none, none, none, none, none, none, none, some w6963, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2066, none, some w4975, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w14726
]
private def group8_pathWords22 : PathTable 10 := ⟨#[
  0, 156072773425, 251665994785, 298141119265, 0, 0, 517983327265, 591152960545, 663693448225,
  728117957665, 0, 0, 0, 298141119250, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 372211396900, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  457824211525, 517986259525, 591203078725, 663696380485, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 663693108310, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591201050935, 655625560375, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 663123792760, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 714376034185,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754543921, 15711228961, 18633749281, 23263212321, 0, 32383587361, 36946990113,
  40923190305, 45218157601, 0, 0, 15729124674, 18633749266, 23263212306, 0, 32373957954,
  36947060034, 41480840514, 45507372354, 0, 0, 0, 0, 0, 0,
  32386662931, 36950065683, 40926265875, 45221233171, 0, 0, 0, 0, 23262081316,
  28614013220, 32374141220, 36950192420, 41481023780, 45507555620, 0, 0, 0, 0,
  0, 28595917381, 32386519621, 36949922373, 40926122565, 45221089861, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40922850390, 45217817686, 0, 0,
  0, 0, 0, 0, 0, 37150269751, 41445237047, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41445237624, 44648502136,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44648511369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990398533, 0, 2590184005, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2590327351
]⟩

private def group8_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨28896675385879, group8_pathWords22, 3, [4, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group8_pathWords22.checked 28896675385879 = true from checked_of_cells (cells := group8_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w4838, some w84, some w390, none, some w3317, some w11, none, none,
  none, some w2, none, some w83, none, none, some w3316, none, none, none, none, none,
  some w3423, none, some w205, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w202, some w3150, some w749, some w4353,
  some w959, some w41, none, none, some w17, some w399, some w203, some w3390, none, some w5012, some w7941, none,
  none, none, none, none, some w18219, some w5814, some w3064, some w512, some w16, some w465, none, none,
  none, none, some w581, some w22, none, none, some w639, none, none, none, none, none,
  none, some w720, some w21, some w618, some w1240, none, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17400, none, some w1759, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w17681
]
private def group8_pathWords23 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 372211401265, 434991899425, 517986402865, 0, 654786863905,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  654786863890, 0, 0, 0, 0, 0, 372211401235, 0, 517986402835,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 22675039009, 27186996001, 32374150177, 36311573281,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 22675038994, 27186995986, 0,
  36311573266, 40924178994, 0, 0, 0, 0, 0, 23262085651, 28614017555,
  32386662931, 36950065683, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 0, 40926589220, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 36350136901, 40926589509, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1951834913,
  0, 2557911841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2560823879
]⟩

private def group8_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨28896675512855, group8_pathWords23, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group8_pathWords23.checked 28896675512855 = true from checked_of_cells (cells := group8_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w3693, some w1, some w2510, none, none, some w13357, some w1424, some w15661, some w11, none, none,
  none, some w2509, none, none, none, none, none, none, none, none, none, none,
  none, none, some w15611, some w3315, some w184, some w0, none, none, none, none, some w4020, none,
  none, none, none, none, none, none, none, none, none, some w4023, some w31198, some w13399,
  some w1531, some w18, none, none, none, none, none, none, some w3874, some w173, some w4419, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w9221, none, some w2498, some w188,
  some w2816, some w41, none, none, some w17, some w399, some w9220, none, some w15137, some w2757, some w18844, none,
  none, none, none, none, none, none, some w3064, some w362, some w16, some w465, none, none,
  none, none, some w581, some w10159, some w27462, some w15252, some w2152, some w165, none, none, none, none,
  none, some w720, some w10196, some w1691, some w160, some w2348, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group8_pathWords24 : PathTable 10 := ⟨#[
  0, 156069628465, 251665994785, 298090799905, 0, 0, 522009859105, 582407836705, 650858877985,
  728121033265, 0, 0, 0, 298090799890, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 522012934675,
  595245482515, 663696523795, 728121033235, 0, 0, 0, 0, 371406287140, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444942455365, 522012791365, 595245339205, 663696380485, 728120889925, 0, 0, 0, 0,
  0, 0, 522009519190, 582407496790, 650858538070, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23212892961, 0, 32383587361, 36946990113,
  40973521953, 45507564577, 0, 0, 15729124674, 18630615826, 23212892946, 0, 32625616194,
  36400489794, 40678679874, 0, 0, 0, 0, 0, 0, 0,
  32386662931, 36899734035, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27808903460, 32625799460, 37202833700, 41481023780, 45507555620, 0, 0, 0, 0,
  0, 27793756741, 32386519621, 36899590725, 40926122565, 45221089861, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group8_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨28913855123991, group8_pathWords24, 3, [6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group8_pathWords24.checked 28913855123991 = true from checked_of_cells (cells := group8_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, none, some w977, none, some w1277, some w50, none, none, none, some w25,
  none, none, some w1038, none, some w1336, some w56, none, none, none, none, some w27, some w344,
  none, none, some w4035, none, none, none, none, none, none, some w31, none, none,
  some w834, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w372, some w14, none, none, none,
  none, none, none, none, some w1518, some w399, some w15, none, some w1445, some w2341, some w1821, some w88,
  none, none, none, some w1642, some w111, none, some w1446, some w1946, some w1850, some w93, none, none,
  none, none, some w1919, some w82, some w895, some w11421, some w1315, none, none, none, none, none,
  none, some w400, some w86, some w1422, some w4808, none, none, none, none, none, none, none,
  some w479, some w90, some w1947, none, none, none, none, none, none, none, none, some w662,
  some w11496, none, none, none, none, none, none, none, none, none, some w711, some w114,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w9960, some w9094, none, none,
  none, none, some w2870, none, none, none, none, some w14483, none, none, none, none,
  some w3516, none, none, none, none, none, none, none, none, none, some w7277
]
private def group8_pathWords25 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 517986402610, 0,
  663696523570, 728121033010, 0, 0, 0, 298089816595, 0, 0, 517986402595,
  0, 663696523555, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 0, 654825431380, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630615841, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 15711228946, 18630615826, 23211909906, 0, 32374150162,
  36950065458, 41481032722, 45507564562, 0, 0, 0, 18630615571, 23211909651, 0,
  32374150163, 36950065443, 41481032723, 45507564563, 0, 0, 0, 0, 23211946516,
  27793175060, 32373940564, 36350140756, 40926589460, 0, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36350140741, 40926589461, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 40973243478, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 40973243751, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 981951762, 1164413490, 0, 0,
  0, 0, 2557911826, 0, 0, 0, 0, 1164413475, 0,
  0, 0, 0, 2557911571, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557911572
]⟩

private def group8_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨29034114204239, group8_pathWords25, 3, [1, 2, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group8_pathWords25.checked 29034114204239 = true from checked_of_cells (cells := group8_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, none, some w713, none, some w765, some w13, none, none,
  none, some w2, none, none, some w712, none, some w764, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  none, none, some w5084, none, none, none, none, none, none, some w66, none, none,
  some w1029, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1329, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1897, some w2438, some w372, some w14, none, some w6924, some w1287,
  some w80, some w1346, none, none, some w183, some w399, some w15, none, some w7360, some w1314, some w85, some w1367,
  none, none, none, some w1642, some w111, none, none, none, none, none, none, none,
  none, none, some w2210, some w168, some w1322, some w9293, some w1524, none, none, none, none, none,
  none, some w752, some w169, some w1504, some w6493, none, none, none, none, none, none, none,
  some w862, some w174, some w2342, none, none, none, none, none, none, none, none, some w1053,
  some w15310, none, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, some w14454, none, some w8380,
  none, none, none, none, some w2283, none, none, none, none, some w9094, none, none,
  none, none, some w3812, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w5782
]
private def group8_pathWords26 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 0, 517986403105, 0, 663696524065,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 517986403090, 0,
  663696524050, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  0, 0, 654825362260, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 655554200935, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11416261681, 14049315361, 18630615841, 23211909921, 0, 32386663201, 36950065953,
  40926266145, 45221233441, 0, 0, 14049315234, 18630615826, 23211909906, 0, 32386663186,
  36950065938, 40926266130, 45221233426, 0, 0, 0, 18630615571, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211942196,
  27793170740, 32373871444, 36350071636, 40926585140, 0, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 36350071621, 40926585141, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 40972137558, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 40972137831, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 713516337, 0, 1164413473, 0, 0, 0,
  0, 2590327585, 0, 0, 0, 0, 1164413490, 0, 0,
  0, 0, 2590327570, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557911604
]⟩

private def group8_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨29034114204455, group8_pathWords26, 3, [0, 1, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group8_pathWords26.checked 29034114204455 = true from checked_of_cells (cells := group8_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w974, none, some w59, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, some w205, none, some w184, some w0, none, none, none, none, some w7, none,
  some w265, none, none, none, none, none, none, none, none, some w4, some w1456, none,
  some w1531, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, none, some w2498, some w188,
  some w2816, some w41, none, none, some w17, some w399, some w15, none, some w254, none, none, none,
  none, none, none, some w1642, some w111, none, some w3064, some w512, some w16, some w465, none, none,
  none, none, some w581, some w22, some w2022, some w1143, some w2152, some w165, none, none, none, none,
  none, some w720, some w10196, some w2447, some w160, some w2348, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2869, none, none, none, some w2960, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4975, some w11207, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4549
]
private def group8_pathWords27 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361491887665, 0, 517983327265, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 517986402835,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517981943380, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517986259525, 0, 663696380485, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 0, 32383587361, 36946990113,
  40973521953, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 32373957954,
  0, 0, 0, 0, 0, 0, 18630615571, 23211909651, 0,
  32386662931, 36950065683, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 32374141220, 36945606228, 41481023780, 45507555620, 0, 0, 0, 0,
  0, 27793756741, 32386519621, 36949922373, 40926122565, 45221089861, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450746657, 0, 0,
  0, 2592564001, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2590184005, 2826318405, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719180681
]⟩

private def group8_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨29034114208279, group8_pathWords27, 3, [0, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group8_pathWords27.checked 29034114208279 = true from checked_of_cells (cells := group8_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w137, none, some w713, none, some w765, some w13, none, none,
  none, some w2, some w136, none, some w712, none, some w764, some w12, none, none, none, some w25,
  some w744, none, none, none, none, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, some w1405, none,
  some w1029, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1329, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1897, none, none, some w3971, none, some w6924, none,
  some w80, none, none, none, none, none, some w5524, none, some w7360, none, some w85, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w169, none, some w2394, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w18915, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14453, none, none,
  some w2869, none, some w24169, none, some w2283, none, none, none, none, none, some w6046, none,
  some w24168, none, some w3812, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6848, none, some w6412, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w24755
]
private def group8_pathWords28 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 362514326305, 0, 517986403105, 0, 663696524065,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 517986403090, 0,
  663696524050, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 0, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 655554200935, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11416261681, 0, 0, 22657147681, 0, 32386663201, 0,
  40926266145, 0, 0, 0, 0, 0, 22657147666, 0, 32386663186,
  0, 40926266130, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373871429, 0, 40926585669, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40972137575, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 713516081, 0, 0, 1450746657, 0, 2024162081,
  0, 2590327585, 0, 0, 0, 0, 0, 1450746642, 0,
  2024162066, 0, 2590327570, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990333253, 0, 2560758597, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2585867367
]⟩

private def group8_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨29034114212391, group8_pathWords28, 2, [0, 1, 4, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group8_pathWords28.checked 29034114212391 = true from checked_of_cells (cells := group8_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, none, some w977, none, some w1277, some w50, none, none, none, none,
  none, none, some w1038, none, some w1336, some w56, none, none, none, none, some w27, none,
  none, none, some w598, none, none, none, none, none, none, some w31, none, none,
  some w834, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3140, some w130, some w372, some w14, none, none, none,
  none, none, none, none, some w1518, some w399, some w15, some w1618, some w1445, some w2341, some w1821, some w88,
  none, none, none, some w11274, none, none, some w1446, some w1946, some w1850, some w93, none, none,
  none, none, some w1919, some w82, some w18459, none, some w1315, some w1009, none, none, none, none,
  none, some w2118, some w86, some w1422, some w3546, none, none, none, none, none, none, none,
  some w2120, some w90, some w1947, none, none, none, none, none, none, none, none, some w2124,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23540, none, none,
  none, none, some w2870, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w10043
]
private def group8_pathWords29 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 517986402610, 0,
  663696523570, 728121033010, 0, 0, 0, 0, 0, 0, 517986402595,
  0, 663696523555, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9571886401, 15729124673, 18630615841, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 15711228946, 18630615826, 23211909906, 27180702258, 32374150162,
  36950065458, 41481032722, 45507564562, 0, 0, 0, 18633818403, 0, 0,
  32374150163, 36950065443, 41481032723, 45507564563, 0, 0, 0, 0, 23211946516,
  27793175060, 32231368276, 0, 40926589460, 43790136916, 0, 0, 0, 0,
  0, 27793760581, 32373940549, 36350140741, 40926589253, 0, 0, 0, 0,
  0, 0, 0, 32383308886, 36946711638, 40973243478, 0, 0, 0,
  0, 0, 0, 0, 0, 37096605031, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164613650, 0, 0,
  0, 0, 2557911826, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557911828
]⟩

private def group8_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨28896677347855, group8_pathWords29, 3, [1, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group8_pathWords29.checked 28896677347855 = true from checked_of_cells (cells := group8_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w132, none, none, none, none, none,
  some w26, some w2, none, none, some w131, none, some w1277, some w50, none, none, none, none,
  none, none, some w1038, none, some w1336, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  some w834, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3140, some w130, some w372, some w4330, some w245, some w3982, none,
  some w4000, none, none, none, some w1518, some w399, some w4565, some w258, some w3981, some w2341, some w4173, some w88,
  none, none, none, none, some w26523, none, some w1446, some w1946, some w1850, some w93, none, none,
  none, none, some w1919, some w82, none, none, some w1315, none, none, none, none, none,
  none, some w2118, some w86, some w1422, some w3546, some w1542, none, none, none, none, none, none,
  some w2120, some w90, some w1947, none, none, none, none, none, none, none, none, some w2124,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w11117, none, some w2870, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2871
]
private def group8_pathWords30 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 508224447265, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 508224447250, 0,
  663696523570, 728121033010, 0, 0, 0, 0, 0, 0, 517986402595,
  0, 663696523555, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9571886401, 15729124673, 18630615841, 22690571041, 27188110113, 32285041441, 0,
  40874976033, 0, 0, 0, 15711228946, 18630615826, 22690571026, 27188110098, 32285041426,
  36950065458, 40874976018, 45507564562, 0, 0, 0, 0, 23263199523, 0,
  32374150163, 36950065443, 41481032723, 45507564563, 0, 0, 0, 0, 23211946516,
  27793175060, 0, 0, 40926589460, 0, 0, 0, 0, 0,
  0, 27793760581, 32373940549, 36350140741, 40926589253, 43789879141, 0, 0, 0,
  0, 0, 0, 32383308886, 36946711638, 40973243478, 0, 0, 0,
  0, 0, 0, 0, 0, 37096605031, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2024166418, 0, 2557911826, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586920295
]⟩

private def group8_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨28896692027919, group8_pathWords30, 3, [1, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group8_pathWords30.checked 28896692027919 = true from checked_of_cells (cells := group8_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, none, none, some w713, none, some w765, some w13, none, none,
  none, none, none, none, some w712, none, some w764, some w12, none, none, none, some w25,
  none, none, some w921, none, none, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, none, none,
  some w1029, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1329, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1897, some w2438, some w209, some w10132, some w11319, some w6924, some w1287,
  some w80, some w1346, none, none, some w183, none, some w10131, none, some w7360, some w1314, some w85, some w1367,
  none, none, none, some w1642, some w11295, some w1373, some w9264, none, some w9339, none, none, none,
  none, none, some w2210, some w168, none, none, some w1524, none, none, none, none, none,
  none, some w2496, some w169, some w1504, some w2394, some w2451, none, none, none, none, none, none,
  some w2540, some w174, some w2342, none, none, none, none, none, none, none, none, some w2678,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24069, none, some w2283, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2434
]
private def group8_pathWords31 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 0, 517986403105, 0, 663696524065,
  728121033505, 0, 0, 0, 0, 0, 0, 517986403090, 0,
  663696524050, 728121033490, 0, 0, 0, 298089816595, 0, 0, 508224446995,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 655554200935, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11416261681, 14049315361, 18630613537, 23263200033, 27188109873, 32386663201, 36950065953,
  40926266145, 45221233441, 0, 0, 14049315234, 0, 23263200018, 0, 32386663186,
  36950065938, 40926266130, 45221233426, 0, 0, 0, 18630615571, 22690570771, 27188109843,
  32285041171, 0, 40874975763, 0, 0, 0, 0, 0, 23211942196,
  27793170740, 0, 0, 40926585140, 0, 0, 0, 0, 0,
  0, 27793691461, 32373871429, 36350071621, 40926585669, 43506763621, 0, 0, 0,
  0, 0, 0, 32382202966, 36945605718, 40972137558, 0, 0, 0,
  0, 0, 0, 0, 0, 37078910311, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1990738721,
  0, 2590327585, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586002791
]⟩

private def group8_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨28759253074471, group8_pathWords31, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group8_pathWords31.checked 28759253074471 = true from checked_of_cells (cells := group8_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, none, some w977, none, some w1277, some w50, none, none, none, none,
  none, none, some w1038, none, some w1336, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w944, none,
  some w834, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3140, some w130, some w372, some w14, none, none, none,
  none, none, none, none, some w1518, some w399, some w15, none, some w1445, some w2341, some w1821, some w88,
  none, none, none, none, none, none, some w1446, some w1946, some w1850, some w93, none, none,
  none, none, some w1919, some w82, some w1672, none, some w1315, none, none, none, none, none,
  none, some w2118, some w11373, some w1422, some w11478, none, none, none, none, none, none, none,
  some w2120, some w90, some w1947, none, none, none, none, none, none, none, none, some w2124,
  some w113, some w2452, none, none, none, none, none, none, none, none, some w1576, some w114,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w9090, none, none, none,
  some w2427, none, some w2870, none, none, none, none, none, none, none, some w17481, none,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2871
]
private def group8_pathWords32 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 517986402610, 0,
  663696523570, 728121033010, 0, 0, 0, 0, 0, 0, 517986402595,
  0, 663696523555, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9571886401, 15729124673, 18630615841, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 15711228946, 18630615826, 23211909906, 0, 32374150162,
  36950065458, 41481032722, 45507564562, 0, 0, 0, 0, 0, 0,
  32374150163, 36950065443, 41481032723, 45507564563, 0, 0, 0, 0, 23211946516,
  27793175060, 31819706900, 0, 40926589460, 0, 0, 0, 0, 0,
  0, 27793760581, 32323608901, 36350140741, 40913543493, 0, 0, 0, 0,
  0, 0, 0, 32383308886, 36946711638, 40973243478, 0, 0, 0,
  0, 0, 0, 0, 0, 37096605031, 41391572327, 43789866631, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 981881874, 0, 0, 0,
  1988731666, 0, 2557911826, 0, 0, 0, 0, 0, 0,
  0, 2024166419, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586920295
]⟩

private def group8_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨28896742359567, group8_pathWords32, 3, [1, 2, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group8_pathWords32.checked 28896742359567 = true from checked_of_cells (cells := group8_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, none, none, some w713, none, some w765, some w13, none, none,
  none, none, none, none, some w712, none, some w764, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, some w1557, none,
  some w1029, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1329, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1897, some w2438, some w209, some w1282, none, some w6924, some w1287,
  some w80, some w1346, none, none, some w183, none, none, none, some w7360, some w1314, some w85, some w1367,
  none, none, none, some w1642, some w111, none, none, none, none, none, none, none,
  none, none, some w2210, some w168, some w2389, none, some w1524, none, none, none, none, none,
  none, some w2496, some w11372, some w1504, some w11477, none, none, none, none, none, none, none,
  some w2540, some w174, some w2342, none, none, none, none, none, none, none, none, some w2678,
  some w167, some w2548, none, none, none, none, none, none, none, none, some w1904, some w161,
  none, none, none, none, none, none, none, none, none, some w1998, none, none,
  none, none, none, none, none, none, none, none, none, some w17207, none, none,
  none, none, some w1499, none, some w2430, none, none, none, none, none, none, none,
  some w6054, none, some w6860, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2434
]
private def group8_pathWords33 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 0, 517986403105, 0, 663696524065,
  728121033505, 0, 0, 0, 0, 0, 0, 517986403090, 0,
  663696524050, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 509115241285, 0, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 655554200935, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11416261681, 14049315361, 18630613537, 23211909681, 0, 32386663201, 36950065953,
  40926266145, 45221233441, 0, 0, 14049315234, 0, 0, 0, 32386663186,
  36950065938, 40926266130, 45221233426, 0, 0, 0, 18630615571, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211942196,
  27793170740, 31819702580, 0, 40926585140, 0, 0, 0, 0, 0,
  0, 27793691461, 32323539781, 36350071621, 40913474373, 0, 0, 0, 0,
  0, 0, 0, 32382202966, 36945605718, 40972137558, 0, 0, 0,
  0, 0, 0, 0, 0, 37078910311, 41373877607, 43506751111, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877608, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751113, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 713446449, 0, 0, 0, 0, 2019902241,
  0, 2556773153, 0, 0, 0, 0, 0, 0, 0,
  2019902226, 0, 2556773138, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586002791
]⟩

private def group8_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨28759303406119, group8_pathWords33, 3, [0, 1, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group8_pathWords33.checked 28759303406119 = true from checked_of_cells (cells := group8_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, some w7440, none, some w977, some w1044, some w1277, some w50, none, none, none, some w7439,
  none, none, some w1038, none, some w1336, some w56, none, none, none, none, some w27, none,
  some w8690, none, some w7480, some w461, none, none, none, none, none, some w31, none, none,
  some w834, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1518, some w399, none, none, some w1445, none, some w1821, none,
  none, none, none, some w7848, none, none, some w1446, none, some w1850, none, none, none,
  none, none, none, none, some w10184, none, some w1315, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w113, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14467, some w2799, none, none,
  some w11117, none, some w2870, none, none, none, none, some w2800, none, none, some w17481, none,
  some w611, none, none, none, none, none, none, none, some w1685, none, some w10043, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2871
]
private def group8_pathWords34 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361205557810, 0, 517986402610, 581519383090,
  663696523570, 728121033010, 0, 0, 0, 298089877795, 0, 0, 517986402595,
  0, 663696523555, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517831108180, 0, 623368500820, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15711228946, 18630615826, 0, 0, 32374150162,
  0, 41481032722, 0, 0, 0, 0, 18630617363, 0, 0,
  32374150163, 0, 41481032723, 0, 0, 0, 0, 0, 0,
  0, 32364537428, 0, 40926589460, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 979863826, 1164413202, 0, 0,
  2024166418, 0, 2557911826, 0, 0, 0, 0, 1164413203, 0,
  0, 2024166419, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 2023371284, 0, 2557911828, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586920295
]⟩

private def group8_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨28896943686159, group8_pathWords34, 2, [1, 2, 3, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group8_pathWords34.checked 28896943686159 = true from checked_of_cells (cells := group8_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w152, none, none, none,
  some w26, some w2, some w769, none, some w977, none, some w151, some w50, none, none, none, none,
  some w1010, none, some w1038, none, some w1336, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  some w834, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3140, some w130, some w372, some w14, none, none, some w290,
  some w2985, none, none, none, some w1518, some w399, some w15, some w2076, some w1445, some w292, some w1821, some w88,
  none, none, none, none, some w1598, some w2288, some w1446, some w1946, some w1850, some w93, none, none,
  none, none, some w1919, some w82, none, none, some w1315, none, none, none, none, none,
  none, some w2118, some w86, some w1422, some w3546, none, none, none, none, none, none, none,
  some w2120, some w90, some w1947, none, none, none, none, none, none, none, none, some w2124,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3260, none, some w2870, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2871
]
private def group8_pathWords35 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 0, 517986402610, 0,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562595, 0, 517986402595,
  0, 663696523555, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9571886401, 15729124673, 18630615841, 23211909921, 0, 0, 36344996641,
  40926267953, 0, 0, 0, 15711228946, 18630615826, 23211909906, 27793178930, 32374150162,
  36344996626, 41481032722, 45507564562, 0, 0, 0, 0, 23211910163, 27793178915,
  32374150163, 36950065443, 41481032723, 45507564563, 0, 0, 0, 0, 23211946516,
  27793175060, 0, 0, 40926589460, 0, 0, 0, 0, 0,
  0, 27793760581, 32373940549, 36350140741, 40926589253, 0, 0, 0, 0,
  0, 0, 0, 32383308886, 36946711638, 40973243478, 0, 0, 0,
  0, 0, 0, 0, 0, 37096605031, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1985258258, 0, 2557911826, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586920295
]⟩

private def group8_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨29446431064591, group8_pathWords35, 3, [1, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group8_pathWords35.checked 29446431064591 = true from checked_of_cells (cells := group8_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w592, none, some w713, none, some w765, some w13, none, none,
  none, none, some w591, none, some w712, none, some w764, some w12, none, none, none, some w25,
  none, none, none, none, some w541, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, none, none,
  some w1029, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1329, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1897, some w2438, some w209, some w6451, some w1142, some w6924, some w1287,
  some w80, some w1346, none, none, some w183, none, some w6450, some w1128, some w7360, some w1314, some w85, some w1367,
  none, none, none, some w1642, some w111, none, none, some w957, some w2079, none, none, none,
  none, none, some w2210, some w168, none, none, some w1524, none, none, none, none, none,
  none, some w2496, some w169, some w1504, some w2394, none, none, none, none, none, none, none,
  some w2540, some w174, some w2342, none, none, none, none, none, none, none, none, some w2678,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w7789, none, some w2283, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2434
]
private def group8_pathWords36 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 371390563105, 0, 517986403105, 0, 663696524065,
  728121033505, 0, 0, 0, 0, 371390563090, 0, 517986403090, 0,
  663696524050, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 655554200935, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11416261681, 14049315361, 18630613537, 23211950881, 27793179425, 32386663201, 36950065953,
  40926266145, 45221233441, 0, 0, 14049315234, 0, 23211950866, 27793179410, 32386663186,
  36950065938, 40926266130, 45221233426, 0, 0, 0, 18630615571, 23211909651, 0,
  0, 36344996371, 40926267939, 0, 0, 0, 0, 0, 23211942196,
  27793170740, 0, 0, 40926585140, 0, 0, 0, 0, 0,
  0, 27793691461, 32373871429, 36350071621, 40926585669, 0, 0, 0, 0,
  0, 0, 0, 32382202966, 36945605718, 40972137558, 0, 0, 0,
  0, 0, 0, 0, 0, 37078910311, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2023375649,
  0, 2590327585, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586002791
]⟩

private def group8_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨29308992111143, group8_pathWords36, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group8_pathWords36.checked 29308992111143 = true from checked_of_cells (cells := group8_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w788, some w977, none, some w1277, some w50, none, none, none, none,
  none, some w731, some w1038, none, some w1336, some w56, none, none, none, none, some w27, none,
  none, none, some w550, none, none, none, none, none, none, some w31, none, none,
  some w834, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3140, some w130, some w372, some w14, none, none, none,
  some w353, none, none, none, some w1518, some w399, some w15, some w1343, some w1445, some w2341, some w363, some w88,
  none, none, none, none, none, some w1354, some w1446, some w1946, some w1850, some w93, none, none,
  none, none, some w1919, some w82, none, some w997, some w1315, none, none, none, none, none,
  none, some w2118, some w86, some w1422, some w3546, none, none, none, none, none, none, none,
  some w2120, some w90, some w1947, none, none, none, none, none, none, none, none, some w2124,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w11117, none, some w2870, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2871
]
private def group8_pathWords37 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 517986402610, 0,
  663696523570, 728121033010, 0, 0, 0, 0, 0, 444690940195, 517986402595,
  0, 663696523555, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9571886401, 15729124673, 18630615841, 23211909921, 0, 0, 0,
  40926290721, 0, 0, 0, 15711228946, 18630615826, 23211909906, 27793183762, 32374150162,
  36950065458, 40926290706, 45507564562, 0, 0, 0, 0, 0, 27793183763,
  32374150163, 36950065443, 41481032723, 45507564563, 0, 0, 0, 0, 23211946516,
  27793175060, 0, 36345360916, 40926589460, 0, 0, 0, 0, 0,
  0, 27793760581, 32373940549, 36350140741, 40926589253, 0, 0, 0, 0,
  0, 0, 0, 32383308886, 36946711638, 40973243478, 0, 0, 0,
  0, 0, 0, 0, 0, 37096605031, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2024166418, 0, 2557911826, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586920295
]⟩

private def group8_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨29996186878479, group8_pathWords37, 3, [1, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group8_pathWords37.checked 29996186878479 = true from checked_of_cells (cells := group8_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, none, some w120, some w713, none, some w765, some w13, none, none,
  none, none, none, some w119, some w712, none, some w764, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  none, none, some w428, none, none, none, none, none, none, some w66, none, none,
  some w1029, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1329, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1897, some w2438, some w209, some w1282, some w6909, some w6924, some w1287,
  some w80, some w1346, none, none, some w183, none, none, some w6908, some w7360, some w1314, some w85, some w1367,
  none, none, none, some w1642, some w111, none, none, none, some w1167, none, none, none,
  none, none, some w2210, some w168, none, some w1584, some w1524, none, none, none, none, none,
  none, some w2496, some w169, some w1504, some w2394, none, none, none, none, none, none, none,
  some w2540, some w174, some w2342, none, none, none, none, none, none, none, none, some w2678,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17438, none, some w2283, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2434
]
private def group8_pathWords38 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 444690940705, 517986403105, 0, 663696524065,
  728121033505, 0, 0, 0, 0, 0, 444690940690, 517986403090, 0,
  663696524050, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 655554200935, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11416261681, 14049315361, 18630613537, 23211909681, 27793900321, 32386663201, 36950065953,
  40926266145, 45221233441, 0, 0, 14049315234, 0, 0, 27793900306, 32386663186,
  36950065938, 40926266130, 45221233426, 0, 0, 0, 18630615571, 23211909651, 0,
  0, 0, 40926290451, 0, 0, 0, 0, 0, 23211942196,
  27793170740, 0, 36345356596, 40926585140, 0, 0, 0, 0, 0,
  0, 27793691461, 32373871429, 36350071621, 40926585669, 0, 0, 0, 0,
  0, 0, 0, 32382202966, 36945605718, 40972137558, 0, 0, 0,
  0, 0, 0, 0, 0, 37078910311, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1990542113,
  0, 2590327585, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586002791
]⟩

private def group8_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨29858747925031, group8_pathWords38, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group8_pathWords38.checked 29858747925031 = true from checked_of_cells (cells := group8_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, none, some w147, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, some w184, some w0, none, none, none, none, some w7, some w109,
  some w72, none, some w746, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, none, none, some w837,
  some w959, some w41, none, none, some w17, some w399, some w15, none, none, none, none, none,
  none, none, none, some w1994, some w319, none, none, some w3284, some w16, some w465, none, none,
  none, none, some w581, some w22, some w352, some w3405, some w4809, none, none, none, none, none,
  none, some w146, some w21, none, some w583, none, none, none, none, none, none, none,
  some w159, some w471, some w2125, none, none, none, none, none, none, none, none, some w200,
  some w4003, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2654, none,
  none, none, none, some w6064, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1223,
  some w6410, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1966
]
private def group8_pathWords39 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 0, 591218950705, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 0, 654885070420, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 0, 0, 36951184417,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18562386339, 22588918179, 0,
  0, 37168169491, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 32373936724, 36409779796, 40930316884, 0, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36409779286, 40930316886, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40973182311, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 980833313, 0, 0, 0, 0,
  2323010593, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271560211, 2557891091, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586912376
]⟩

private def group8_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨31095698508439, group8_pathWords39, 3, [0, 2, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group8_pathWords39.checked 31095698508439 = true from checked_of_cells (cells := group8_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, some w147, some w388, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, some w184, some w0, none, none, none, none, some w7, some w109,
  none, some w3878, some w6578, some w801, none, none, none, none, none, some w4, none, some w118,
  some w1531, some w18, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, none, some w2498, some w3162,
  some w2816, some w41, none, none, some w17, some w399, some w15, none, some w254, none, some w3067, none,
  none, none, none, some w522, none, none, none, some w3284, some w16, some w465, none, none,
  none, none, some w581, some w22, some w1541, some w2544, some w2152, some w165, none, none, none, none,
  none, some w146, some w21, some w7383, some w6951, some w897, none, none, none, none, none, none,
  some w159, some w471, some w2125, none, none, none, none, none, none, none, none, some w200,
  some w4003, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1442, some w7291,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2284
]
private def group8_pathWords40 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 591218950705, 654885409825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591218807380, 663696380500, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 591218807365, 663696380485, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 0, 32383587361, 36410119201,
  40973521953, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 32373957954,
  0, 40930338114, 0, 0, 0, 0, 17807411619, 0, 0,
  0, 37168169491, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 32373957924, 36951175460, 41481023780, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36951175461, 41481023781, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36409779286, 40930316886, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40973182311, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557882660, 2826318116, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737137545
]⟩

private def group8_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨31095698510487, group8_pathWords40, 3, [3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group8_pathWords40.checked 31095698510487 = true from checked_of_cells (cells := group8_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w59, some w147, some w388, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, some w184, some w0, none, none, none, none, some w7, none,
  some w72, none, some w746, none, none, none, none, none, none, some w4, none, some w118,
  some w1531, some w18, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, none, some w2498, some w3162,
  some w2816, some w41, none, none, some w17, some w399, some w15, none, some w254, none, some w3067, none,
  none, none, none, none, some w319, none, none, some w3284, some w16, some w465, none, none,
  none, none, some w581, some w22, some w3402, some w2544, some w2152, some w165, none, none, none, none,
  none, some w720, some w21, some w15250, some w160, some w2348, none, none, none, none, none, none,
  some w763, some w471, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230, some w5783, none, none, none, none, none, none, none,
  none, none, some w1966
]
private def group8_pathWords41 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983327265, 591218950705, 654885409825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 654885070420, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591218807365, 663696380485, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 0, 32383587361, 36410119201,
  40973521953, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 32373957954,
  0, 40930338114, 0, 0, 0, 0, 0, 22588918179, 0,
  0, 37168169491, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 32383247956, 36951175460, 41481023780, 45507555620, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 37168026181, 40926122565, 45221089861, 0, 0, 0,
  0, 0, 0, 32383247446, 36409779286, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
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
  0, 0, 0, 0, 0, 0, 2309165671, 2560823911, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586912376
]⟩

private def group8_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨31095698512407, group8_pathWords41, 3, [6, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group8_pathWords41.checked 31095698512407 = true from checked_of_cells (cells := group8_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w1452, some w1, some w3, some w137, none, none, some w147, some w460, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, some w184, some w0, none, none, none, none, some w7, some w109,
  some w1699, none, some w15672, none, none, none, none, none, none, some w4, some w211, none,
  some w2840, none, none, none, none, none, none, none, some w1454, none, some w15671, none,
  none, none, none, none, none, none, none, some w1529, some w8069, none, none, none,
  none, none, none, none, none, none, some w1512, none, none, none, none, none,
  none, none, none, none, none, some w1532, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w581, some w22, some w352, none, some w4809, none, none, none, none, none,
  none, some w146, some w21, none, some w583, none, none, none, none, none, none, none,
  some w321, none, some w4175, none, none, none, none, none, none, none, none, none,
  some w3677, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3258, some w6394, some w515, none, some w2433, none,
  none, none, none, none, none, some w12528, some w2282, none, some w14700, none, none, none,
  none, none, none, none, some w17479, none, some w17680, none, none, none, none, none,
  none, none, none, none, some w3959
]
private def group8_pathWords42 : PathTable 10 := ⟨#[
  0, 160096098865, 251665994785, 298089816865, 362514326305, 0, 0, 591218950705, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987620, 0, 654885070180, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 654885069925, 0, 0, 0, 0, 0,
  0, 0, 517982987590, 0, 654885070150, 0, 0, 0, 0,
  0, 0, 0, 0, 591146407015, 655570916455, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249490040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700387190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211946276,
  27793174820, 32373936724, 0, 40930316884, 0, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373936710, 0, 40930316870, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40973182055, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450848548, 1737109796, 2023371044, 0, 2558144804, 0, 0, 0, 0,
  0, 0, 1737109797, 2023371045, 0, 2558144805, 0, 0, 0,
  0, 0, 0, 0, 2023952966, 0, 2560823878, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586911847
]⟩

private def group8_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨31095698514583, group8_pathWords42, 2, [3, 4, 5, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group8_pathWords42.checked 31095698514583 = true from checked_of_cells (cells := group8_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, some w147, some w460, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, some w184, some w0, none, none, none, none, some w7, none,
  some w72, none, some w746, none, none, none, none, none, none, some w4, some w1244, none,
  some w8066, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w3971, none, none, some w837,
  some w959, some w41, none, none, some w17, some w399, some w5524, none, none, none, none, none,
  none, none, none, none, some w319, none, none, some w3284, some w16, some w465, none, none,
  none, none, some w581, some w22, some w3402, some w3405, some w5847, none, none, none, none, none,
  none, some w720, some w21, some w11425, some w583, none, none, none, none, none, none, none,
  some w321, some w471, some w4175, none, none, none, none, none, none, none, none, some w376,
  some w3677, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2654, none,
  none, none, none, some w6064, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1223,
  some w12620, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1966
]
private def group8_pathWords43 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 591218950705, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 654885070420, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987845, 0, 654885070405, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 22657147681, 0, 0, 36951184417,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 22657147666, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 22588918179, 0,
  0, 37168169491, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 32383247956, 36409779796, 40973182548, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 36409779781, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373936710, 36409779286, 40930316870, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 40973182055, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 980833313, 0, 0, 0, 0,
  2323010593, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271560211, 2557886995, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586912376
]⟩

private def group8_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨31095698516503, group8_pathWords43, 3, [0, 2, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group8_pathWords43.checked 31095698516503 = true from checked_of_cells (cells := group8_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w147, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, some w184, some w0, none, none, none, none, some w7, some w109,
  none, some w97, some w2463, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w4334, none, some w837,
  some w959, some w41, none, none, some w17, some w399, some w15, none, none, none, none, none,
  none, none, none, some w522, none, some w277, none, some w3284, some w16, some w465, none, none,
  none, none, some w581, some w22, some w352, some w3541, some w4809, none, none, none, none, none,
  none, some w146, some w21, some w284, some w583, none, none, none, none, none, none, none,
  some w159, some w471, some w2125, none, none, none, none, none, none, none, none, some w200,
  some w4003, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, none, none, some w6064, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w9140, some w2433, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w5500
]
private def group8_pathWords44 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 591218950705, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146415700, 655570925140, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27181681201, 0, 36951184417,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 17807411619, 0, 27181681059,
  0, 37168169491, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 32373936724, 37095634516, 40930316884, 0, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946650981, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36409779286, 40930316886, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40973182311, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 0, 0,
  2323010593, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2309448996, 2558144804, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586990200
]⟩

private def group8_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨31095698571927, group8_pathWords44, 3, [0, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group8_pathWords44.checked 31095698571927 = true from checked_of_cells (cells := group8_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w182, none, some w147, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, some w184, some w0, none, none, none, none, some w7, none,
  some w72, some w97, some w746, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w4334, none, some w837,
  some w959, some w41, none, none, some w17, some w399, some w15, none, none, none, none, none,
  none, none, none, some w1967, some w319, some w277, none, some w3284, some w16, some w465, none, none,
  none, none, some w581, some w22, some w3402, some w3405, some w5847, none, none, none, none, none,
  none, some w720, some w21, some w284, some w583, none, none, none, none, none, none, none,
  some w763, some w471, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, none, none, some w6064, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14672, some w2433, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1966
]
private def group8_pathWords45 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 0, 591218950705, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 654885070420, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27181681201, 0, 36951184417,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18625300899, 22588918179, 27181681059,
  0, 37168169491, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 32383247956, 36409779796, 40973182548, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 36946650981, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36409779286, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 0, 0,
  2323010593, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2318476884, 2558144804, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586912376
]⟩

private def group8_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨31095698573847, group8_pathWords45, 3, [0, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group8_pathWords45.checked 31095698573847 = true from checked_of_cells (cells := group8_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, some w59, some w147, some w388, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, some w184, some w0, none, none, none, none, some w7, none,
  none, some w4415, some w8078, some w790, none, none, none, none, none, some w4, none, some w118,
  some w1531, some w18, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w4334, some w2498, some w3162,
  some w2816, some w41, none, none, some w17, some w399, some w15, none, some w254, none, some w3067, none,
  none, none, none, none, none, some w277, none, some w3284, some w16, some w465, none, none,
  none, none, some w581, some w22, none, some w2544, some w2152, some w165, none, none, none, none,
  none, some w720, some w21, some w15250, some w160, some w2348, none, none, none, none, none, none,
  some w763, some w471, some w756, none, none, none, none, none, none, none, none, some w1355,
  some w9346, none, none, none, none, none, none, none, none, none, some w1449, some w37,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24195, none, some w2960, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w24839
]
private def group8_pathWords46 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 517983327265, 591218950705, 654885409825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591214491220, 663692064340, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 0, 591218807365, 663696380485, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27181681201, 32383587361, 36410119201,
  40973521953, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 32373957954,
  0, 40930338114, 0, 0, 0, 0, 0, 0, 27181681059,
  0, 37168169491, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 36951175460, 41481023780, 45507555620, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 37168026181, 40926122565, 45221089861, 0, 0, 0,
  0, 0, 0, 32383247446, 36409779286, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 40973521959, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861157769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2050380833,
  0, 2592564001, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2587251751
]⟩

private def group8_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨31095698575895, group8_pathWords46, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group8_pathWords46.checked 31095698575895 = true from checked_of_cells (cells := group8_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w182, none, some w147, some w460, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, some w184, some w0, none, none, none, none, some w7, none,
  none, some w97, some w2463, none, none, none, none, none, none, some w4, some w211, some w1176,
  some w10445, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w372, some w3971, none, none, some w837,
  some w959, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w581, none, none, some w3541, some w343, none, none, none, none, none,
  none, none, none, some w15249, some w583, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w509, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  some w5767, none, none, some w6064, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3258, none, none, some w11139, some w2433, none,
  none, none, none, none, none, none, none, some w2660, some w2381, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4756
]
private def group8_pathWords47 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 434906896945, 0, 591218950705, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 655570925140, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146415685, 655570925125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630615841, 22657147681, 0, 0, 36951184417,
  41481032737, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211946276,
  0, 0, 37095634516, 41390601812, 0, 0, 0, 0, 0,
  0, 0, 0, 37095634501, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 1416078113, 0, 0,
  2323010593, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450848548, 0, 0, 2318562900, 2558144804, 0, 0, 0, 0,
  0, 0, 0, 0, 2275611205, 2560823877, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586986104
]⟩

private def group8_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨31095698579991, group8_pathWords47, 2, [0, 3, 4, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group8_pathWords47.checked 31095698579991 = true from checked_of_cells (cells := group8_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w107, some w2562, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, some w184, some w0, none, none, none, none, some w7, some w109,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w1112, some w1831, some w91,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, none, none, some w5562,
  some w418, some w41, none, none, some w17, some w399, some w15, none, none, some w246, some w6942, none,
  none, none, none, some w522, none, none, none, some w3284, some w16, some w465, none, none,
  none, none, some w581, some w22, some w352, some w1388, some w15312, some w2993, none, none, none, none,
  none, some w146, some w21, some w2448, some w4008, some w189, none, none, none, none, none, none,
  some w159, some w8561, some w13159, some w1003, none, none, none, none, none, none, none, some w200,
  some w4003, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6064, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w5500
]
private def group8_pathWords48 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 591152960545, 655577469985,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591215535190, 663693108310, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 0, 0, 37102179361,
  41397146657, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 0,
  36947060034, 40973591874, 0, 0, 0, 0, 17807411619, 0, 0,
  0, 37168169491, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 32373936724, 36947060004, 40973591844, 45507351124, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36950970949, 41480819269, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936726, 36950970966, 41480819286, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40973182311, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2323010593, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586990200
]⟩

private def group8_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨31095698637463, group8_pathWords48, 3, [0, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group8_pathWords48.checked 31095698637463 = true from checked_of_cells (cells := group8_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w658, some w1, some w3, some w1207, some w84, none, some w147, some w460, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, some w28, some w184, some w0, none, none, none, none, some w7, none,
  some w72, none, some w746, none, none, none, none, none, none, some w4, none, some w252,
  some w15674, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w186, some w11741, none, none, none,
  none, none, none, none, none, none, some w429, none, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, some w12757, some w505, some w372, some w202, some w3150, none, some w837,
  some w959, some w41, none, none, some w17, some w399, some w203, some w3390, none, none, none, none,
  none, none, none, none, some w3056, none, none, some w3284, some w16, some w465, none, none,
  none, none, some w581, some w22, some w3402, some w3405, some w5847, none, none, none, none, none,
  none, some w720, some w21, some w13062, some w583, none, none, none, none, none, none, none,
  some w763, some w471, some w756, none, none, none, none, none, none, none, none, some w13061,
  some w2024, none, none, none, none, none, none, none, none, none, some w2546, some w1769,
  none, none, none, none, none, none, none, none, none, some w2300, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w11065, none, none, some w6064, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2660, some w2381, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1867
]
private def group8_pathWords49 : PathTable 10 := ⟨#[
  0, 164625947185, 251665994785, 298089816865, 369979071025, 434991899425, 0, 591218950705, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 654885070420, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146411845, 655570921285, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 655570920775, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10289121841, 15711228961, 18630615841, 22675039009, 27186996001, 0, 36951184417,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 22675038994, 27186995986, 0,
  0, 0, 0, 0, 0, 0, 0, 23123691939, 0,
  0, 37168169491, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 32383247956, 36409779796, 40973182548, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 37095630661, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36409779286, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095630151, 41390597447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391903864, 43774268536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43795171209, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1417192225, 0, 0,
  2323010593, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2275611205, 2560823877, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911864
]⟩

private def group8_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨31095698770455, group8_pathWords49, 3, [0, 4, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group8_pathWords49.checked 31095698770455 = true from checked_of_cells (cells := group8_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1362, some w84, none, some w147, some w460, some w11, none, none,
  none, some w2, some w1361, some w83, none, none, none, none, none, none, none, none,
  none, none, none, some w28, some w184, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w127,
  some w2840, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14971, some w3150, none, some w837,
  some w959, some w41, none, none, some w17, some w399, some w18191, some w3390, none, none, none, none,
  none, none, none, none, none, none, none, some w3284, some w16, some w465, none, none,
  none, none, some w581, some w22, none, none, none, none, none, none, none, none,
  none, some w720, some w21, some w11424, some w583, none, none, none, none, none, none, none,
  some w321, some w471, some w4175, none, none, none, none, none, none, none, none, some w376,
  some w3677, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w17313, none, none, some w6064, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2660, some w2381, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1867
]
private def group8_pathWords50 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370567389985, 434991899425, 0, 591218950705, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 370567389970, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146403685, 654885069925, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23160464161, 27186996001, 0, 36951184417,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 23160464146, 27186995986, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 37168169491, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 36409779301, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373936710, 36409779286, 40930316870, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 40973182055, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1447535393, 0, 0,
  2323010593, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2275611205, 2560823877, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911864
]⟩

private def group8_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨31095698776599, group8_pathWords50, 3, [0, 4, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group8_pathWords50.checked 31095698776599 = true from checked_of_cells (cells := group8_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w107, some w2562, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, some w28, some w184, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  some w2919, none, none, none, none, none, none, none, some w5, some w1112, some w1831, some w91,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w202, some w3150, none, some w5562,
  some w418, some w41, none, none, some w17, some w399, some w203, some w3390, none, some w246, some w6942, none,
  none, none, none, none, none, none, none, some w3284, some w16, some w465, none, none,
  none, none, some w581, some w22, none, none, none, none, none, none, none, none,
  none, some w720, some w21, some w2448, some w4008, some w189, none, none, none, none, none, none,
  some w763, some w18782, some w181, some w3858, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3259, none, some w24506, some w2068, none, none, none,
  none, none, none, none, none, some w1372, some w612, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1867
]
private def group8_pathWords51 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 591152960545, 655577469985,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 655570913125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591215535190, 663693108310, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 22675039009, 27186996001, 0, 37102179361,
  41397146657, 45507564577, 0, 0, 15729124674, 18630615826, 22675038994, 27186995986, 0,
  36947060034, 40973591874, 0, 0, 0, 0, 0, 0, 0,
  0, 37168169491, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 36950970949, 41480819269, 45507351109, 0, 0, 0,
  0, 0, 0, 32383247446, 37164754006, 40922850390, 45217817686, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1738740293, 0, 2322797125, 2557678149, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911864
]⟩

private def group8_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨31095698899479, group8_pathWords51, 3, [4, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group8_pathWords51.checked 31095698899479 = true from checked_of_cells (cells := group8_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w147, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, some w184, some w0, none, none, none, none, some w7, some w155,
  none, some w97, some w2463, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w126, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w372, none, some w302, none, some w837,
  some w959, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4995, none, some w3541, some w343, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w471, some w756, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w355, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, some w6843, none, some w6064, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6391, none, some w11139, some w2433, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w12592, some w612, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w5499
]
private def group8_pathWords52 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 591218950705, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591146415700, 655570925140, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630615841, 0, 27238441761, 0, 36951184417,
  41481032737, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27238478116, 0, 37095634516, 41390601812, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36409779286, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 1702404897, 0,
  2323010593, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1702506788, 0, 2318562900, 2558144804, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2318476374, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586985848
]⟩

private def group8_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨31095699096087, group8_pathWords52, 2, [0, 3, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group8_pathWords52.checked 31095699096087 = true from checked_of_cells (cells := group8_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w147, some w460, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, some w28, some w184, some w0, none, none, none, none, some w7, some w155,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  some w2919, none, none, none, none, none, none, none, some w5, some w1560, some w126, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w202, some w3150, none, some w837,
  some w959, some w41, none, none, some w17, some w399, some w203, some w3390, none, none, none, none,
  none, none, none, none, none, none, none, some w3284, some w16, some w465, none, none,
  none, none, some w581, some w4995, none, none, none, none, none, none, none, none,
  none, some w720, some w21, some w6141, some w583, none, none, none, none, none, none, none,
  some w763, some w471, some w756, none, none, none, none, none, none, none, none, some w286,
  some w5033, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3259, none, some w2660, some w2381, none, none, none,
  none, none, none, none, none, some w12592, some w612, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1867
]
private def group8_pathWords53 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 591218950705, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 655570913125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403670, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 22675039009, 27186996001, 0, 36951184417,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 22675038994, 27186995986, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 37168169491, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27238478116, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 37095622501, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36409779286, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 40973182039, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1738740293, 0, 2275611205, 2560823877, 0, 0, 0,
  0, 0, 0, 0, 0, 2318476374, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911864
]⟩

private def group8_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨31095699292695, group8_pathWords53, 3, [4, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group8_pathWords53.checked 31095699292695 = true from checked_of_cells (cells := group8_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w753, some w1, some w314, none, none, none, some w147, some w38, some w11, none, none,
  none, some w313, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, some w184, some w0, none, none, none, none, some w276, some w3706,
  none, none, none, none, none, none, none, none, none, some w175, none, none,
  none, none, none, none, none, none, none, none, some w179, none, some w180, none,
  none, none, none, none, none, none, none, some w6, some w1661, some w53, none, none,
  none, none, none, none, none, none, some w144, none, none, none, none, none,
  none, none, none, none, none, some w425, none, none, none, none, none, none,
  none, none, none, none, none, some w12755, some w505, some w18095, some w2490, none, none, some w5011,
  some w959, some w283, none, none, some w17, some w18094, some w2489, none, none, none, some w267, none,
  none, none, none, some w18079, none, none, none, some w3284, some w16, some w465, none, none,
  none, none, some w18210, some w2888, some w15143, none, some w1555, none, none, none, none, none,
  none, some w12885, some w2891, none, some w2898, none, none, none, none, none, none, none,
  some w12961, some w471, some w13156, some w2991, none, none, none, none, none, none, none, some w200,
  some w11540, some w1184, none, none, none, none, none, none, none, none, some w13153, some w2680,
  none, none, none, none, none, none, none, none, none, some w13204, none, none,
  none, none, none, none, none, none, none, none, none, none, some w8378, none,
  none, none, none, none, some w193, some w2531, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w6410, some w4759, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17856
]
private def group8_pathWords54 : PathTable 10 := ⟨#[
  0, 156069697585, 251665994785, 298091905825, 0, 0, 0, 591218950705, 662372242465,
  728121033265, 0, 0, 0, 298091905810, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 663696523795, 728121033235, 0, 0, 0, 0, 371423981860, 445225570900,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  445225570885, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 526539367510, 0, 663441450070, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 663623976295, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 663410188600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 718958367625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040809521, 15711228961, 18630738721, 23213998881, 0, 0, 35340571681,
  41481032737, 43896951841, 0, 0, 15729124674, 18630738706, 23213998866, 0, 0,
  0, 41398265154, 0, 0, 0, 0, 17807419779, 0, 0,
  0, 37168169491, 40926265875, 45221233171, 0, 0, 0, 0, 23213912356,
  27826598180, 32908710484, 0, 41398265124, 0, 0, 0, 0, 0,
  0, 27826598181, 32908710469, 0, 41465090629, 0, 0, 0, 0,
  0, 0, 0, 32908710486, 36409779286, 41465090646, 44966159446, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41476498791, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41463128376, 44934897976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44934763401, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 947278881, 0, 0, 0, 0,
  0, 2557891617, 2826327073, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2557891091, 2808431123, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2808423305
]⟩

private def group8_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨31095706894999, group8_pathWords54, 3, [0, 2, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group8_pathWords54.checked 31095706894999 = true from checked_of_cells (cells := group8_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w753, some w1, some w314, some w3700, none, none, some w147, some w38, some w11, none, none,
  none, some w313, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, some w184, some w0, none, none, none, none, some w276, none,
  some w885, none, some w886, none, none, none, none, none, none, some w175, none, none,
  none, none, none, none, none, none, none, none, some w179, none, some w180, none,
  none, none, none, none, none, none, none, some w6, some w1661, some w53, none, none,
  none, none, none, none, none, none, some w144, none, none, none, none, none,
  none, none, none, none, none, some w425, none, none, none, none, none, none,
  none, none, none, none, none, some w25772, some w505, some w18095, some w2490, none, none, some w5011,
  some w959, some w283, none, none, some w17, some w18094, some w2489, none, none, none, some w267, none,
  none, none, none, none, some w11291, none, none, some w3284, some w16, some w465, none, none,
  none, none, some w18210, some w2888, some w27477, some w3405, some w13158, some w13208, none, none, none, none,
  none, some w26934, some w2891, none, some w2898, none, none, none, none, none, none, none,
  some w27476, some w471, some w3682, some w2991, none, none, none, none, none, none, none, some w927,
  some w170, some w5045, none, none, none, none, none, none, none, none, some w3852, some w2680,
  none, none, none, none, none, none, none, none, none, some w5865, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w7281
]
private def group8_pathWords55 : PathTable 10 := ⟨#[
  0, 156069697585, 251665994785, 298091905825, 361422821425, 0, 0, 591218950705, 662372242465,
  728121033265, 0, 0, 0, 298091905810, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 663696523795, 728121033235, 0, 0, 0, 0, 371423981860, 0,
  526539368020, 0, 663441450580, 0, 0, 0, 0, 0, 0,
  445225570885, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 526539367510, 0, 663441450070, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 663623976295, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 663410188600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 718958367625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754355761, 15711228961, 18630738721, 23213998881, 0, 0, 35340571681,
  41481032737, 43896951841, 0, 0, 15729124674, 18630738706, 23213998866, 0, 0,
  0, 41398265154, 0, 0, 0, 0, 0, 22588926339, 0,
  0, 37168169491, 40926265875, 45221233171, 0, 0, 0, 0, 23213912356,
  27826598180, 32886564436, 36409779796, 41476499028, 44966159956, 0, 0, 0, 0,
  0, 27825214021, 32908710469, 0, 41465090629, 0, 0, 0, 0,
  0, 0, 0, 32886563926, 36409779286, 41476498518, 44966159446, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 40853718375, 45148685671, 0,
  0, 0, 0, 0, 0, 0, 0, 41463136824, 44934897976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44934898569, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2591568164
]⟩

private def group8_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨31095706896919, group8_pathWords55, 3, [0, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group8_pathWords55.checked 31095706896919 = true from checked_of_cells (cells := group8_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w147, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, some w28, some w184, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, none, none, some w837,
  some w959, some w41, none, none, some w17, some w399, some w15, none, none, none, none, none,
  none, none, none, some w1642, some w111, none, none, some w3284, some w16, some w465, none, none,
  none, none, some w581, some w22, none, none, none, none, none, none, none, none,
  none, some w720, some w21, none, some w583, none, none, none, none, none, none, none,
  some w763, some w471, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2654, none,
  none, none, none, some w6064, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1223,
  some w4546, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6413
]
private def group8_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 591218950705, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  591218950675, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 0, 0, 36951184417,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18630615571, 23211909651, 0,
  0, 37168169491, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36409779286, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 980833313, 0, 0, 0, 0,
  2323010593, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271560211, 2557891619, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586072696
]⟩

private def group8_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨31233137459735, group8_pathWords56, 3, [0, 2, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group8_pathWords56.checked 31233137459735 = true from checked_of_cells (cells := group8_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, some w84, none, none, none, none, none, none,
  some w26, some w2, none, some w83, none, some w1028, some w1277, some w50, none, none, none, some w25,
  none, some w322, none, some w1135, some w1336, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w694,
  some w9481, none, none, none, none, none, none, none, some w34, none, some w978, none,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w372, some w202, some w3150, none, none,
  none, none, none, none, some w1518, some w399, some w203, some w3390, none, some w1903, some w1821, some w88,
  none, none, none, some w1642, some w1120, some w10142, none, some w1744, some w1850, some w93, none, none,
  none, none, some w1919, some w82, none, none, none, none, none, none, none, none,
  none, some w2118, some w86, some w18774, some w1726, none, none, none, none, none, none, none,
  some w2120, some w1551, some w1947, none, none, none, none, none, none, none, none, some w2124,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w5763, none, none, none,
  none, some w17594, some w398, none, none, none, none, none, none, none, none, some w24507,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6070
]
private def group8_pathWords57 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 434991899425, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434991899410, 0, 591218950450,
  663696523570, 728121033010, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  591218950435, 663696523555, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 655571896165, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654885131350, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630615841, 22675039009, 27186996001, 0, 0,
  0, 0, 0, 0, 15711228946, 18630615826, 22675038994, 27186995986, 0,
  36951184402, 41481032722, 45507564562, 0, 0, 0, 18630615571, 22675038739, 27186995731,
  0, 36951184403, 41481032723, 45507564563, 0, 0, 0, 0, 23211946516,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793760581, 32373940549, 37096605541, 40930320709, 0, 0, 0, 0,
  0, 0, 0, 32383308886, 36409840726, 40973243478, 0, 0, 0,
  0, 0, 0, 0, 0, 37096605031, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 980833298, 0, 0, 0,
  0, 2323010578, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 2323010579, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586973304
]⟩

private def group8_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨31233137721871, group8_pathWords57, 3, [1, 2, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group8_pathWords57.checked 31233137721871 = true from checked_of_cells (cells := group8_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w9425, some w8028, some w1028, some w1277, some w50, none, none, none, some w30213,
  none, none, none, some w1135, some w1336, some w56, none, none, none, none, some w27, none,
  none, some w15640, some w7480, some w461, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w978, none,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3140, some w130, some w372, some w14, none, none, none,
  none, none, none, none, some w1518, some w399, some w15, some w18269, some w2444, some w1903, some w1821, some w88,
  none, none, none, some w26174, some w26491, some w12850, some w15077, some w1744, some w1850, some w93, none, none,
  none, none, some w1919, some w82, none, some w15205, some w8564, some w1746, none, none, none, none,
  none, some w2118, some w86, some w27880, some w1726, some w1203, none, none, none, none, none, none,
  some w2120, some w1551, some w1947, none, none, none, none, none, none, none, none, some w2124,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17594, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24523
]
private def group8_pathWords58 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434892208690, 508217100850, 591218950450,
  663696523570, 728121033010, 0, 0, 0, 298091843875, 0, 0, 0,
  591218950435, 663696523555, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 588716340820, 623368500820, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654885131350, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9571886401, 15729124673, 18630615841, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 15711228946, 18630615826, 23211909906, 27180763698, 31763569202,
  36951184402, 41481032722, 45507564562, 0, 0, 0, 18630740243, 23213936931, 27180763043,
  31763568803, 36951184403, 41481032723, 45507564563, 0, 0, 0, 0, 23211946516,
  27793175060, 0, 36796266068, 38984513108, 43781748308, 0, 0, 0, 0,
  0, 27793760581, 32373940549, 36794771301, 40930320709, 43790206821, 0, 0, 0,
  0, 0, 0, 32383308886, 36409840726, 40973243478, 0, 0, 0,
  0, 0, 0, 0, 0, 37096605031, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2323010578, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2437244840
]⟩

private def group8_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨31095966941711, group8_pathWords58, 3, [1, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group8_pathWords58.checked 31095966941711 = true from checked_of_cells (cells := group8_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w84, none, some w147, some w152, some w11, none, none,
  none, some w2, none, some w83, none, none, some w151, none, none, none, none, none,
  some w195, none, none, some w28, some w184, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  some w2919, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w505, none, some w202, none, none, some w290,
  some w959, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w3972, none, none, some w3284, some w16, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6141, some w583, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w140, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2654, none,
  some w5207, none, none, some w6064, some w7805, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w17321, none, none, some w1223,
  some w14731, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2660, some w2381, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1867
]
private def group8_pathWords59 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 434991899425, 0, 591218950705, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  591218950675, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 655570913125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15711228961, 0, 22675039009, 0, 0, 36344996641,
  41481032737, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 23211950611, 0,
  0, 37168169491, 40926265875, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 37095622501, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 980833313, 0, 1450484513, 0, 0,
  2323010593, 2557780769, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1450852883,
  0, 0, 2271560211, 2592555539, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2275611205, 2560823877, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911864
]⟩

private def group8_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨31645454582295, group8_pathWords59, 2, [0, 2, 4, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group8_pathWords59.checked 31645454582295 = true from checked_of_cells (cells := group8_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w788, none, some w1028, some w1277, some w50, none, none, none, none,
  none, some w731, none, some w1135, some w1336, some w56, none, none, none, none, some w27, none,
  none, none, some w550, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w978, none,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3140, some w130, some w372, some w14, none, none, none,
  some w353, none, none, none, some w1518, some w399, some w15, some w1343, some w1920, some w1903, some w363, some w88,
  none, none, none, none, none, some w1354, some w2169, some w1744, some w1850, some w93, none, none,
  none, none, some w1919, some w82, none, some w997, some w3286, none, none, none, none, none,
  none, some w2118, some w86, none, some w1726, none, none, none, none, none, none, none,
  some w2120, some w1551, some w1947, none, none, none, none, none, none, none, none, some w2124,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165
]
private def group8_pathWords60 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 0, 591218950450,
  663696523570, 728121033010, 0, 0, 0, 0, 0, 444690940195, 0,
  591218950435, 663696523555, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654885131350, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9571886401, 15729124673, 18630615841, 23211909921, 0, 0, 0,
  40926290721, 0, 0, 0, 15711228946, 18630615826, 23211909906, 27793183762, 32374079794,
  36951184402, 40926290706, 45507564562, 0, 0, 0, 0, 0, 27793183763,
  32374079779, 36951184403, 41481032723, 45507564563, 0, 0, 0, 0, 23211946516,
  27793175060, 0, 36345360916, 40926290708, 0, 0, 0, 0, 0,
  0, 27793760581, 32373940549, 0, 40930320709, 0, 0, 0, 0,
  0, 0, 0, 32383308886, 36409840726, 40973243478, 0, 0, 0,
  0, 0, 0, 0, 0, 37096605031, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270
]⟩

private def group8_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨32195210134031, group8_pathWords60, 3, [1, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group8_pathWords60.checked 32195210134031 = true from checked_of_cells (cells := group8_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w390, some w147, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, some w28, some w184, some w0, none, none, none, none, some w7, none,
  some w72, none, some w746, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w505, none, none, none, some w749, some w837,
  some w959, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3064, some w3284, some w16, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2654, none,
  none, none, some w10011, some w6064, some w1759, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14613, some w1223,
  some w2872, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230, some w5783, none, none, none, none, none, none, none,
  none, none, some w1966
]
private def group8_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517986402865, 591218950705, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  591218950675, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 654885070420, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15711228961, 0, 0, 0, 32374150177, 36951184417,
  41481032737, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  32386662931, 37168169491, 40926265875, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 980833313, 0, 0, 0, 2024166433,
  2323010593, 2557911841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2053456403, 2271560211, 2590327315, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671, 2560823911, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586912376
]⟩

private def group8_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨33294721763863, group8_pathWords61, 2, [0, 2, 6, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group8_pathWords61.checked 33294721763863 = true from checked_of_cells (cells := group8_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, some w147, some w388, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, some w28, some w184, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w1456, some w118,
  some w1531, some w18, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, none, some w2498, some w3162,
  some w2816, some w41, none, none, some w17, some w399, some w15, none, some w254, none, some w3067, none,
  none, none, none, none, none, none, some w3064, some w3284, some w16, some w465, none, none,
  none, none, some w581, some w22, some w2022, some w2544, some w2152, some w165, none, none, none, none,
  none, some w720, some w10196, some w15250, some w160, some w2348, none, none, none, none, none, none,
  some w763, some w471, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w24196, none, some w4975, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group8_pathWords62 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 591218950705, 654885409825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  591218950675, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517986259525, 591218807365, 663696380485, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 0, 32383587361, 36410119201,
  40973521953, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 32373957954,
  0, 40930338114, 0, 0, 0, 0, 0, 0, 0,
  32386662931, 37168169491, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 32374141220, 36951175460, 41481023780, 45507555620, 0, 0, 0, 0,
  0, 27793756741, 32386519621, 37168026181, 40926122565, 45221089861, 0, 0, 0,
  0, 0, 0, 32383247446, 36409779286, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2053313093, 0, 2590184005, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group8_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨33294721765911, group8_pathWords62, 3, [4, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group8_pathWords62.checked 33294721765911 = true from checked_of_cells (cells := group8_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w2904, some w1, some w1776, none, none, some w390, some w107, some w2562, some w11, none, none,
  none, some w1775, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, some w28, some w184, some w0, none, none, none, none, some w2995, none,
  none, none, none, none, none, none, none, none, none, some w2998, none, some w3088,
  some w15675, none, none, none, none, none, none, none, some w5, some w1112, some w1831, some w91,
  none, none, none, none, none, none, none, some w2916, some w13416, none, none, none,
  none, none, none, none, none, none, some w2923, none, none, none, none, none,
  none, none, none, none, none, some w2927, none, none, none, none, none, none,
  none, none, none, none, none, some w17971, some w505, some w14918, some w2441, none, some w749, some w5562,
  some w418, some w41, none, none, some w17, some w14917, some w2594, none, none, some w246, some w6942, none,
  none, none, none, none, none, none, some w3064, some w3284, some w16, some w465, none, none,
  none, none, some w18218, some w4579, none, some w4798, some w28649, none, none, none, none, none,
  none, some w18389, some w21, some w28220, some w5039, some w189, none, none, none, none, none, none,
  some w763, some w18782, some w181, some w3858, none, none, none, none, none, none, none, some w18781,
  some w4377, none, none, none, none, none, none, none, none, none, some w6161, some w4179,
  none, none, none, none, none, none, none, none, none, some w6963, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2654, none,
  none, none, some w17396, none, some w24753, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14613, none,
  some w2872, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w14726
]
private def group8_pathWords63 : PathTable 10 := ⟨#[
  0, 156072773425, 251665994785, 298141119265, 0, 0, 517986402865, 591152960545, 655577469985,
  728121033265, 0, 0, 0, 298141119250, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  591218950675, 663696523795, 728121033235, 0, 0, 0, 0, 372211396900, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  457824211525, 0, 591203078725, 655627588165, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591215535190, 663693108310, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591201050935, 655625560375, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 663123792760, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 714376034185,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754543921, 15711228961, 18633749281, 23263212321, 0, 32374150177, 37102179361,
  41397146657, 45507564577, 0, 0, 15729124674, 18633749266, 23263212306, 0, 0,
  36947060034, 40973591874, 0, 0, 0, 0, 0, 0, 0,
  32386662931, 37168169491, 40926265875, 45221233171, 0, 0, 0, 0, 23262081316,
  28614013220, 0, 36950192420, 40976724260, 0, 0, 0, 0, 0,
  0, 28595917381, 32373936709, 37152297541, 41447264837, 45507351109, 0, 0, 0,
  0, 0, 0, 32383247446, 37164754006, 40922850390, 45217817686, 0, 0,
  0, 0, 0, 0, 0, 37150269751, 41445237047, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41445237624, 44648502136,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44648511369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 980833313, 0, 0, 0, 1940280353,
  0, 2561045281, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2053456403, 0, 2590327315, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2590327351
]⟩

private def group8_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨33294721892887, group8_pathWords63, 3, [0, 2, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group8_pathWords63.checked 33294721892887 = true from checked_of_cells (cells := group8_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch88 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group8_seed0, group8_seed1, group8_seed2, group8_seed3, group8_seed4, group8_seed5, group8_seed6, group8_seed7, group8_seed8, group8_seed9, group8_seed10, group8_seed11, group8_seed12, group8_seed13, group8_seed14, group8_seed15, group8_seed16, group8_seed17, group8_seed18, group8_seed19, group8_seed20, group8_seed21, group8_seed22, group8_seed23, group8_seed24, group8_seed25, group8_seed26, group8_seed27, group8_seed28, group8_seed29, group8_seed30, group8_seed31, group8_seed32, group8_seed33, group8_seed34, group8_seed35, group8_seed36, group8_seed37, group8_seed38, group8_seed39, group8_seed40, group8_seed41, group8_seed42, group8_seed43, group8_seed44, group8_seed45, group8_seed46, group8_seed47, group8_seed48, group8_seed49, group8_seed50, group8_seed51, group8_seed52, group8_seed53, group8_seed54, group8_seed55, group8_seed56, group8_seed57, group8_seed58, group8_seed59, group8_seed60, group8_seed61, group8_seed62, group8_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end
