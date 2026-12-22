module
import Lean
import all RamseyC11.CliqueEarChecking

import all RamseyC11.EightEdgeEars.Part01Segment011


section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group60_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, some w477, some w1111, some w453, none, some w50, none, none, none, some w1490,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, some w19486,
  none, some w2183, some w598, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w32786,
  none, none, none, none, none, none, none, some w39, none, some w3095, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w25877, some w691, some w291, some w14, some w3153, none, some w1421,
  none, some w141, none, none, some w950, some w51, some w15, some w1618, some w851, none, some w11526, some w142,
  none, none, none, some w134, some w3058, some w3152, some w4780, none, some w123, some w93, none, none,
  none, none, some w787, some w82, some w3060, none, some w684, some w1276, none, none, none, none,
  none, some w26836, some w86, none, some w1057, some w5047, none, none, none, none, none, none,
  some w27281, some w90, some w28282, some w5291, none, none, none, none, none, none, none, some w27511,
  some w113, some w11608, none, none, none, none, none, none, none, none, some w1002, some w1485,
  none, none, none, none, none, none, none, none, none, some w19113, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  some w24015, none, none, some w14769, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w8405, none, none, some w12718, none, none, none, none,
  none, none, none, none, none, some w7293
]
private def group60_pathWords0 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 444690813970, 508217039410, 581519358610,
  0, 728121033010, 0, 0, 0, 298089261475, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444548621140,
  0, 581518922260, 662265427540, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 726442186870, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700776007015, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11177125761, 13581641025, 18630611505, 23211909921, 27792651585, 0, 36344932641,
  0, 45507564321, 0, 0, 13226113170, 18630613554, 23211909906, 27180702258, 32373953554,
  0, 41395058706, 45507564306, 0, 0, 0, 18630611475, 23211354531, 27792643155,
  31763564835, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 31763108372, 0, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27784288821, 32373940549, 0, 41391589221, 45402392421, 0, 0, 0,
  0, 0, 0, 32231760726, 36946711638, 39247419510, 43798500438, 0, 0,
  0, 0, 0, 0, 0, 34671834471, 41391572327, 45501003111, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43845648681, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  1985157266, 0, 0, 2740353042, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2022839126, 0, 0, 2843812694, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2837525863
]⟩

private def group60_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902097941263, group60_pathWords0, 3, [1, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 40
  validPaths := (show group60_pathWords0.checked 17902097941263 = true from checked_of_cells (cells := group60_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w2555, some w148, some w1561, some w11, none, none,
  none, some w2, none, none, none, none, some w1396, none, none, none, none, some w1490,
  none, none, some w1528, none, none, some w0, none, none, none, none, some w7, some w19486,
  some w19540, none, some w19814, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w19810, some w32793,
  none, none, none, none, none, none, none, some w6, none, some w1610, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w3007, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, none, some w4777, none, none,
  some w79, some w141, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w22, none, none, some w162, some w19112, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w28290, some w2219, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w19113, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, some w149, none, none, some w772, some w2437, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, some w2432, some w25668,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612, some w12718, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17798
]
private def group60_pathWords1 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 508217764225, 581519448625, 662268372865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  662255920450, 0, 0, 0, 0, 298089261475, 0, 0, 508217624995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444548621140,
  508209758500, 0, 662320939300, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662318487670, 726458898550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728017028455, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700490077225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 0, 27792655665, 0, 0,
  40926265905, 45507564321, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793174820, 0, 0, 40926261540, 43845648676, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 39264131190, 45501064278, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43845648681, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 1737073441, 0,
  0, 2557891361, 2844222769, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 2557891364, 2843812692, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830, 2843812694, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2740199817
]⟩

private def group60_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902097941271, group60_pathWords1, 2, [0, 3, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group60_pathWords1.checked 17902097941271 = true from checked_of_cells (cells := group60_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, some w730, none, some w1111, some w453, none, some w50, none, none, none, some w1490,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  some w401, none, some w598, some w2368, none, none, none, none, none, some w31, none, none,
  none, some w2775, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w3095, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, none, none, none,
  none, none, none, none, some w950, some w7846, some w15, some w1618, some w1312, none, some w124, some w88,
  none, none, none, some w134, some w2666, none, some w4780, none, some w123, some w93, none, none,
  none, none, some w787, some w82, some w4153, some w1109, some w3997, some w4382, none, none, none, none,
  none, some w992, some w86, none, some w1057, some w5047, none, none, none, none, none, none,
  some w1022, some w90, none, some w5291, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6837, none, none,
  some w17406, none, none, some w2963, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w1685, none, none, some w10081,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w17792
]
private def group60_pathWords2 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 361154255410, 0, 508217039410, 581519358610,
  0, 728121033010, 0, 0, 0, 298089261475, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 662265427540, 726438278740, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700776407365, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700776007015, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 13226113170, 18624322098, 23211909906, 27180702258, 31763544722,
  0, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22572140835, 0,
  31763564835, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 32365549140, 36946712148, 39243511380, 43798525460, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 0, 41391589221, 45402392421, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 0, 43798500438, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164411186, 0, 0,
  1981323826, 0, 0, 2844221746, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371284, 0, 0, 2837648980, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2737406311
]⟩

private def group60_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902097942031, group60_pathWords2, 3, [1, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group60_pathWords2.checked 17902097942031 = true from checked_of_cells (cells := group60_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, none, some w1558, some w148, some w1561, some w11, none, none,
  none, some w2, none, none, some w1117, none, some w1396, none, none, none, none, some w1490,
  some w1252, none, some w31006, none, none, some w0, none, none, none, none, some w7, none,
  some w401, none, some w598, some w2368, none, none, none, none, none, some w4, some w19534, some w4410,
  none, some w1177, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w32102, some w1610, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w3007, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w14, none, some w820, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w18187, none, some w18415, none, none, none, none, none, none, none,
  none, none, some w21, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  some w4117, none, some w12549, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w7775, none, some w515, none, none, none,
  none, none, none, none, none, none, some w1139
]
private def group60_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 0, 517983061345, 581519448625, 662268372865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  662255920450, 0, 0, 0, 0, 298089261475, 361337686435, 0, 515770689955,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 0, 662265427540, 726438278740, 0, 0, 0, 0, 0,
  444690797125, 507218899525, 581451813445, 0, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662268371335, 728017028455, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700490077225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23211909921, 0, 31763634737, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23111246628,
  0, 31701181220, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 1450742321, 0, 2022851937,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450709796, 0, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333
]⟩

private def group60_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902097942039, group60_pathWords3, 2, [0, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group60_pathWords3.checked 17902097942039 = true from checked_of_cells (cells := group60_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, none, some w464, none, none,
  some w26, some w2, some w698, none, some w1111, some w453, none, some w50, none, none, none, some w1490,
  some w30288, none, some w31005, some w279, none, some w56, none, none, none, none, some w27, none,
  some w72, none, some w598, some w2368, none, none, none, none, none, some w31, some w30870, some w5074,
  some w19802, some w800, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w32106, some w3095, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w15, none, some w1312, none, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w86, none, none, some w1359, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w838, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17294, none,
  some w9993, none, none, some w25670, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w8406, none, none, some w17791, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w12720
]
private def group60_pathWords4 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 361107130210, 0, 508217039410, 581519358610,
  0, 728121033010, 0, 0, 0, 298089261475, 361187649955, 0, 515737266595,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 662265427540, 726438278740, 0, 0, 0, 0, 0,
  444690800965, 507404452165, 581474857285, 662270607685, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662270460295, 700776007015, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 23211909906, 0, 31763544722,
  0, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373940549, 0, 0, 45507551557, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1410898482, 0,
  1985222802, 0, 0, 2843821410, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2022846789, 0, 0, 2737406277, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843816551
]⟩

private def group60_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902097943055, group60_pathWords4, 2, [1, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group60_pathWords4.checked 17902097943055 = true from checked_of_cells (cells := group60_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w2555, some w148, some w1561, some w11, none, none,
  none, some w2, none, none, none, none, some w1396, none, none, none, none, some w1490,
  none, none, some w1528, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, some w598, some w2368, none, none, none, none, none, some w4, none, none,
  some w9485, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w1610, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w3007, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w14, some w4570, some w820, none,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, none, none, some w2026,
  none, none, none, some w134, some w3058, some w2167, some w4783, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w266, some w9353, some w13238, none, none, none, none,
  none, some w87, some w21, none, some w1057, some w10320, none, none, none, none, none, none,
  some w96, some w23, none, some w2219, none, none, none, none, none, none, none, some w115,
  some w35, some w2398, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, none, none, some w193, some w1815, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w3381, some w12654,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25073
]
private def group60_pathWords5 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 508217764225, 581519448625, 662268372865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  662255920450, 0, 0, 0, 0, 298089261475, 0, 0, 508217624995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 662265427540, 726438278740, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662255919685, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728017028455, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700490077225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23211909921, 27181427073, 31763634737, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 0, 43780629826, 0, 0, 0, 18630611475, 23211354531, 27181287843,
  31763634195, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 41390994980, 45501064788, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41391589221, 43780629061, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 45501064278, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45501007207, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 0,
  0, 2557891617, 2844222001, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2586912340, 2736289316, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736289321
]⟩

private def group60_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902097943063, group60_pathWords5, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group60_pathWords5.checked 17902097943063 = true from checked_of_cells (cells := group60_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, some w15522, none, some w422, some w453, none, some w50, none, none, none, some w1490,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  some w13343, none, some w598, some w2368, none, none, none, none, none, some w31, none, some w2310,
  none, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w3095, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, none, some w3063, none,
  none, none, none, none, some w950, some w11266, some w15, some w1618, some w1312, some w607, some w124, some w88,
  none, none, none, some w134, some w2882, none, some w4780, none, some w123, some w93, none, none,
  none, none, some w787, some w82, some w1643, some w2676, some w3997, some w546, none, none, none, none,
  none, some w992, some w86, none, some w564, some w1274, none, none, none, none, none, none,
  some w1022, some w90, none, some w5291, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w15444,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6837, none, none,
  some w14574, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w1685, none, none, some w4762,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w11222
]
private def group60_pathWords6 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 361187654290, 0, 517983327250, 581519358610,
  0, 728121033010, 0, 0, 0, 298089261475, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  515708171860, 0, 662265427540, 726438278740, 0, 0, 0, 0, 0,
  444690800965, 0, 581492613445, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700776007015, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 0, 32365569345, 0,
  0, 0, 0, 0, 13226113170, 18626549778, 23211909906, 27180702258, 31763544722,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22568077155, 0,
  31763564835, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 32365426260, 36343288340, 39243511380, 45507555860, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 0, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 0, 43798500438, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 45402706968,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164411186, 0, 0,
  1983551506, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371284, 0, 0, 2844222228, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843812711
]⟩

private def group60_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902097945103, group60_pathWords6, 3, [1, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group60_pathWords6.checked 17902097945103 = true from checked_of_cells (cells := group60_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w30306, none, some w59, some w148, some w1561, some w11, none, none,
  none, some w2, none, none, none, none, some w1396, none, none, none, none, some w1490,
  none, none, some w1528, none, none, some w0, none, none, none, none, some w7, none,
  some w13343, none, some w598, some w2368, none, none, none, none, none, some w4, some w15571, none,
  some w15692, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w32159, some w1610, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w3007, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w18190, none, some w18421, none, some w18978, some w165, none, none, none, none,
  none, none, some w21, none, some w160, some w15401, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w35, some w2398, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w15400, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w7775, none, some w515, none, some w1442, some w25188,
  none, none, none, none, none, none, some w1139, none, some w4121, some w8458, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5217, some w11222, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25189
]
private def group60_pathWords7 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361475827585, 0, 517983327265, 581519448625, 662268372865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  662255920450, 0, 0, 0, 0, 298089261475, 0, 0, 508217624995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  515708171860, 0, 662265427540, 726438278740, 0, 0, 0, 0, 0,
  444690797125, 507789185605, 0, 662338802245, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662336446855, 728017028455, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700490077225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23146889508,
  0, 31736824100, 0, 41396175140, 45507555620, 0, 0, 0, 0,
  0, 0, 32373936709, 0, 40926122565, 43863511621, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41390589287, 45501007207, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861156233, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450709796, 0, 2023371044, 0, 2557882660, 2741469476, 0, 0, 0,
  0, 0, 0, 2023371333, 0, 2557882949, 2843816517, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2551334247, 2843812711,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2741469481
]⟩

private def group60_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902097945111, group60_pathWords7, 2, [3, 4, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group60_pathWords7.checked 17902097945111 = true from checked_of_cells (cells := group60_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w2555, some w148, some w1561, some w11, none, none,
  none, some w2, some w136, none, none, none, some w1396, none, none, none, none, some w1490,
  some w30324, none, some w1528, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w598, some w2368, none, none, none, none, none, some w4, some w211, none,
  some w5910, some w32784, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w1610, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w3007, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w340, some w14, none, none, none,
  some w79, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w73, none, none, none, some w3997, some w1009, none, none, none, none,
  none, none, none, none, some w28281, some w6173, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w29176, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  some w4306, none, none, none, some w193, some w1843, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w7775, none, none, none, some w9141, some w7284,
  none, none, none, none, none, none, none, none, some w24531, some w8458, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4126
]
private def group60_pathWords8 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 508217764225, 581519448625, 662268372865,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  662255920450, 0, 0, 0, 0, 298089261475, 362513770915, 0, 508217624995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662265427540, 726438278740, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 662265427525, 726438278725, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728017028455, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700490077225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18916942625, 23211909921, 0, 0, 0,
  40926265905, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909924,
  0, 0, 0, 39243511380, 43790136916, 0, 0, 0, 0,
  0, 0, 0, 0, 39243511365, 43790136901, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43780629545, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 1416071457, 0, 0,
  0, 2557891617, 2844222497, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450709796, 0, 0, 0, 2451076692, 2736289364, 0, 0, 0,
  0, 0, 0, 0, 0, 2451076677, 2843816517, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737072009
]⟩

private def group60_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902097949207, group60_pathWords8, 2, [0, 3, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group60_pathWords8.checked 17902097949207 = true from checked_of_cells (cells := group60_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1370, some w2555, some w148, some w1561, some w11, none, none,
  some w30172, some w2, none, none, none, some w745, some w1396, none, none, none, none, some w1490,
  none, some w859, some w1528, some w31228, none, some w0, none, none, none, none, some w7, none,
  none, some w311, some w598, some w15720, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w3564, none, some w789,
  none, none, none, none, none, none, none, some w6, none, some w1610, none, none,
  none, none, none, none, none, none, some w32103, some w3732, none, none, none, none,
  none, none, none, none, none, some w3007, none, none, none, none, none, none,
  none, none, none, none, none, none, some w5234, some w291, some w14, some w4570, some w820, none,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, none, some w1694, some w29910,
  none, none, none, some w134, some w3058, some w5532, some w4783, some w4594, some w16, some w4827, none, none,
  none, none, some w73, some w22, none, some w2980, some w928, some w4014, none, none, none, none,
  none, some w87, some w21, some w5263, some w1057, some w1241, none, none, none, none, none, none,
  some w96, some w23, some w1200, some w1390, none, none, none, none, none, none, none, some w115,
  some w35, some w2398, none, none, none, none, none, none, none, none, some w140, some w29229,
  none, none, none, none, none, none, none, none, none, some w4012, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w14614, none, some w351, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group60_pathWords9 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434902833265, 508217764225, 581519448625, 662268372865,
  728121033265, 0, 0, 251659773250, 298089816850, 0, 0, 0, 591146739010,
  662255920450, 0, 0, 0, 0, 298089261475, 0, 434900535715, 508217624995,
  556036008355, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 662265427540, 700776019540, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 580150436950, 0, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728017028455, 0, 0,
  0, 0, 0, 0, 0, 0, 662268372760, 700472181400, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700490077225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15722632817, 18630611505, 23211909921, 27181427073, 31763634737, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 41390925122, 45501343042, 0, 0, 0, 18630611475, 23211354531, 27181811475,
  31763634195, 36813760275, 40926265875, 45403694867, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36812453460, 41391584852, 45402388052, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36259402309, 41391589221, 45507228229, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40920884310, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45501007207, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43793082136,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43779511337, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2167555431, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group60_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902097973783, group60_pathWords9, 3, [6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group60_pathWords9.checked 17902097973783 = true from checked_of_cells (cells := group60_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, some w464, none, none,
  some w26, some w2, none, some w636, some w1111, some w549, none, some w50, none, none, none, some w1490,
  none, some w30544, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, some w97, some w598, some w8756, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w4028, some w32114, some w506,
  none, none, none, none, none, none, none, some w39, none, some w3095, none, none,
  none, none, none, none, none, none, some w19803, some w411, none, none, none, none,
  none, none, none, none, none, some w19875, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6885, some w291, some w14, none, none, none,
  some w1299, none, none, none, some w950, some w51, some w15, some w1618, some w1312, none, some w124, some w88,
  none, none, none, some w134, some w3058, none, some w4780, some w5018, some w123, some w5590, none, none,
  none, none, some w787, some w82, none, some w407, some w343, some w11609, none, none, none, none,
  none, some w992, some w86, some w6476, some w28745, some w929, none, none, none, none, none, none,
  some w1022, some w90, some w774, some w943, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w19100,
  none, none, none, none, none, none, none, none, none, some w5859, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5775, some w1866, none, some w1738, none, none, none, none,
  none, none, none, some w4118, none, some w936, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group60_pathWords10 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 434886056050, 508217039410, 591146538610,
  0, 728121033010, 0, 0, 0, 298089261475, 0, 434891073955, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 662265427540, 728017040980, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 580519138390, 662271693910, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700776007015, 0, 0,
  0, 0, 0, 0, 0, 0, 662271579160, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700740616585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15722833217, 18630611505, 23211909921, 0, 0, 0,
  41391973697, 0, 0, 0, 13226113170, 18630613554, 23211909906, 27180702258, 31763544722,
  0, 40926265650, 45507564562, 0, 0, 0, 18630611475, 23211354531, 0,
  31763564835, 36816966675, 40926265635, 45406901267, 0, 0, 0, 0, 23211877140,
  27793175060, 0, 36946736724, 41390601812, 45501019732, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36282446149, 41391980869, 45507293509, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43796288536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776304937, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2022839382, 2267223126, 0, 2837648470, 0,
  0, 0, 0, 0, 0, 0, 2300659047, 0, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group60_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902098006543, group60_pathWords10, 3, [5, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 43
  validPaths := (show group60_pathWords10.checked 17902098006543 = true from checked_of_cells (cells := group60_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, some w30545, some w1111, some w473, none, some w50, none, none, none, some w1490,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, some w19615, some w598, some w11776, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w3711, none, some w457,
  none, none, none, none, none, none, none, some w39, none, some w3095, none, none,
  none, none, none, none, none, none, some w47, some w32787, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4561, some w691, some w2117, some w14, none, none, some w5017,
  none, some w5589, none, none, some w25991, some w51, some w15, some w1618, some w1312, none, some w1091, some w88,
  none, none, none, some w134, some w3058, some w5531, some w4780, some w3990, some w123, some w93, none, none,
  none, none, some w4989, some w82, none, some w2294, some w13086, some w2083, none, none, none, none,
  none, some w5253, some w86, some w3839, some w1057, some w739, none, none, none, none, none, none,
  some w5000, some w90, some w761, some w1434, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w28284, some w114,
  none, none, none, none, none, none, none, none, none, some w3686, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5775, some w3261, none, some w1738, none, none, none, none,
  none, none, none, some w4118, none, some w936, none, none, none, none, none, none,
  none, none, none, some w25198
]
private def group60_pathWords11 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 434891078290, 508217039410, 591152960530,
  0, 728121033010, 0, 0, 0, 298089261475, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 554749359700, 662265427540, 728016057940, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 580803236950, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700776007015, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726444430360, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11177256257, 13581641025, 18630289697, 23211909921, 0, 0, 36812842305,
  0, 45402776897, 0, 0, 14870124690, 18630613554, 23211909906, 27180702258, 31763544722,
  0, 41397146642, 45507564562, 0, 0, 0, 18630611475, 23211354531, 27180308595,
  31763564835, 36810544755, 40926265635, 45507564563, 0, 0, 0, 0, 23206728212,
  27793175060, 0, 36810487380, 40821290580, 45400421972, 0, 0, 0, 0,
  0, 27710267717, 32373940549, 36300202309, 41391589221, 45507354949, 0, 0, 0,
  0, 0, 0, 31047423062, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39249663000, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879055657, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2022839382, 2268206166, 0, 2837648470, 0,
  0, 0, 0, 0, 0, 0, 2300659047, 0, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2742440984
]⟩

private def group60_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902098072079, group60_pathWords11, 3, [5, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group60_pathWords11.checked 17902098072079 = true from checked_of_cells (cells := group60_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w30558, some w2555, some w107, some w1561, some w11, none, none,
  none, some w2, none, none, none, none, some w1396, some w11777, none, none, none, some w1490,
  none, none, some w1528, none, none, some w0, none, none, none, none, some w7, none,
  none, some w19615, some w598, some w11776, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w11751, some w91,
  none, none, none, none, none, none, none, some w6, none, some w1610, none, none,
  none, none, none, none, none, none, some w11750, some w32797, none, none, none, none,
  none, none, none, none, none, some w3007, none, none, none, none, none, none,
  none, none, none, none, none, none, some w25992, some w2117, some w14, some w2145, some w820, some w4357,
  some w418, some w41, none, none, some w17, some w51, some w15, none, none, some w246, some w13088, some w2026,
  none, none, none, some w134, some w3058, some w2167, some w4783, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w2294, some w13086, some w2083, none, none, none, none,
  none, some w87, some w21, some w27512, some w11528, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w15403, none, none, none, none, none, none, none, some w115,
  some w35, some w2398, none, none, none, none, none, none, none, none, some w28293, some w13190,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w193, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w5505
]
private def group60_pathWords12 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434909099905, 508217764225, 591152960545, 662268372865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  662255920450, 728017364290, 0, 0, 0, 298089261475, 0, 0, 508217624995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 554749359700, 662265427540, 728016057940, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662356173910, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728017028455, 0, 0,
  0, 0, 0, 0, 0, 0, 662354346520, 726459118360, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700490077225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 14870129025, 18630289697, 23211909921, 27181811505, 31763634737, 36813760305,
  41397146657, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36947060034, 40822596930, 43780629826, 0, 0, 0, 18630611475, 23211354531, 27181287843,
  31763634195, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36810487380, 40821290580, 45400421972, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 34671834981, 41397260869, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 43880883286, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45501007207, 0,
  0, 0, 0, 0, 0, 0, 0, 39264351000, 43879055896,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2557891617, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2742441001
]⟩

private def group60_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902098072087, group60_pathWords12, 3, [0, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group60_pathWords12.checked 17902098072087 = true from checked_of_cells (cells := group60_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w84, none, none, none, some w464, none, none,
  some w26, some w2, some w13298, some w83, some w1111, some w453, none, some w50, none, none, none, some w1490,
  none, some w19465, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, none, some w598, some w2368, none, none, none, none, none, some w31, none, some w694,
  none, some w32556, none, none, none, none, none, none, some w34, none, some w8729, some w19920,
  none, none, none, none, none, none, none, some w39, none, some w3095, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w202, some w3149, none, none,
  none, none, none, none, some w950, some w51, some w203, some w1618, some w1312, none, some w124, some w88,
  none, none, none, some w134, some w26466, some w1311, some w4780, none, some w123, some w93, none, none,
  none, none, some w787, some w82, none, none, some w3997, some w1009, none, none, none, none,
  none, some w992, some w86, some w7369, some w10292, some w19211, none, none, none, none, none, none,
  some w1022, some w90, some w18797, some w5291, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  some w23963, none, none, some w4325, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5775, none, none, some w1738, none, none, none, none,
  none, none, none, none, none, some w25143
]
private def group60_pathWords13 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 434991899425, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 371314956850, 434991899410, 508217039410, 581519358610,
  0, 728121033010, 0, 0, 0, 298089261475, 0, 434991344035, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662265427540, 726438278740, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 700776007525, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265427030, 726438278230, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700776007015, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 22675039009, 27186991665, 0, 0,
  0, 0, 0, 0, 13226113170, 18630613554, 22675038994, 27180702258, 31763544722,
  0, 40926265650, 45507564562, 0, 0, 0, 18630611475, 23207184675, 27186991635,
  31763564835, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 0, 0, 39243511380, 43790136916, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36812441445, 41391589189, 45402392389, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 39243510870, 43798500438, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  1947769394, 0, 0, 2844213554, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2022839382, 0, 0, 2837648470, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2737406279
]⟩

private def group60_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902098203151, group60_pathWords13, 3, [1, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 43
  validPaths := (show group60_pathWords13.checked 17902098203151 = true from checked_of_cells (cells := group60_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w30407, some w84, some w2555, some w148, some w1561, some w11, none, none,
  none, some w2, none, some w83, none, none, some w1396, none, none, none, none, some w1490,
  some w19407, some w19465, some w1528, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w598, some w2368, none, none, none, none, none, some w4, none, some w127,
  none, some w19951, none, none, none, none, none, none, some w5, none, some w8729, some w19920,
  none, none, none, none, none, none, none, some w6, none, some w1610, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w3007, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w202, some w3149, some w820, none,
  some w79, some w41, none, none, some w17, some w51, some w203, some w692, none, none, none, some w2026,
  none, none, none, some w134, some w26468, some w1311, some w4783, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, some w3997, some w1009, none, none, none, none,
  none, some w87, some w21, some w1066, some w10292, some w19211, none, none, none, none, none, none,
  some w96, some w23, some w18797, some w2219, none, none, none, none, none, none, none, some w115,
  some w35, some w2398, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612, some w11223, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25072
]
private def group60_pathWords14 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371315681665, 434991899425, 508217764225, 581519448625, 662268372865,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  662255920450, 0, 0, 0, 0, 298089261475, 371315542435, 434991344035, 508217624995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662265427540, 726438278740, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728017028965, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662265427030, 726438278230, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728017028455, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700490077225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 22675039009, 27186991665, 31763634737, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  0, 0, 43780629826, 0, 0, 0, 18630611475, 23207254035, 27186991635,
  31763634195, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 39243511380, 43790136916, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 41391589189, 45402392389, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 39243510870, 45501064278, 0, 0,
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
  0, 0, 0, 0, 0, 0, 2586911830, 2843812950, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736288809
]⟩

private def group60_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902098203159, group60_pathWords14, 3, [5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 40
  validPaths := (show group60_pathWords14.checked 17902098203159 = true from checked_of_cells (cells := group60_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, some w10398, some w1111, some w453, none, some w50, none, none, none, some w1490,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, some w782,
  none, none, some w598, some w2368, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, none, some w32555,
  none, none, none, none, none, none, none, some w39, none, some w3095, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w303, some w11346, some w6928, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1022, some w90, none, some w5291, none, none, none, none, none, none, none, some w1552,
  none, some w29275, none, none, none, none, none, none, none, none, none, some w5867,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  some w9993, some w894, none, some w2488, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5775, some w6405, none, some w1738, none, none, none, none,
  none, none, none, some w17540, none, some w17875, none, none, none, none, none, none,
  none, none, none, some w5502
]
private def group60_pathWords15 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 443792529970, 508217039410, 581519358610,
  0, 728121033010, 0, 0, 0, 298089261475, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 662265427540, 726438278740, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 700776007030, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700776007015, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 27238441746, 31475669554,
  36326947474, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 0, 43798500438, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 0, 43798500439, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45402375544,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  1985222802, 2271559986, 0, 2844218386, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2022839382, 2300777558, 0, 2837648470, 0,
  0, 0, 0, 0, 0, 0, 2300777559, 0, 2837648471,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736866680
]⟩

private def group60_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902098465295, group60_pathWords15, 2, [1, 5, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group60_pathWords15.checked 17902098465295 = true from checked_of_cells (cells := group60_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w30669, some w2555, some w148, some w1561, some w11, none, none,
  none, some w2, none, none, none, none, some w1396, none, none, none, none, some w1490,
  none, some w15559, some w1528, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, some w598, some w2368, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w15763,
  none, none, none, none, none, none, none, some w6, none, some w1610, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w3007, none, none, none, none, none, none,
  none, none, none, none, none, none, some w414, none, none, some w302, some w820, none,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w26829, some w4783, none, none, some w333, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w96, none, none, some w2219, none, none, none, none, none, none, none, none,
  none, some w15476, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w11040, none,
  none, some w149, some w17403, none, none, some w1671, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17360, some w23980, none,
  none, some w8465, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w9123, none, none, some w11223, none, none, none, none,
  none, none, none, none, none, some w17927
]
private def group60_pathWords16 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 443793254785, 508217764225, 581519448625, 662268372865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  662255920450, 0, 0, 0, 0, 298089261475, 0, 443793115555, 508217624995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 662265427540, 726438278740, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728017028470, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728017028455, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700490077225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729120289, 0, 0, 27238441761, 31763634737, 0,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 27737102355,
  31763634195, 0, 0, 45507494419, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 0, 0, 45501064278, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45501064279, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 843409281, 0, 0, 1737073441, 1967299121,
  0, 0, 2844218401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1702400531, 1967298579, 0, 0, 2844218403, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2014520406, 0, 0, 2843812950, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843812951
]⟩

private def group60_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902098465303, group60_pathWords16, 2, [0, 2, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group60_pathWords16.checked 17902098465303 = true from checked_of_cells (cells := group60_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w143, some w148, some w443, some w11, none, none,
  some w26, some w2, some w285, none, some w624, some w453, some w527, some w50, none, none, none, none,
  none, none, some w417, some w279, none, some w0, none, none, none, none, some w27, none,
  none, none, some w62, some w135, none, none, none, none, none, some w31, none, none,
  some w4205, some w6580, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w3572, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, some w483, some w820, none,
  some w79, some w41, none, none, some w17, some w51, some w15, some w1035, some w1312, none, some w124, some w88,
  none, none, none, some w134, some w6449, some w755, some w1166, some w324, some w16, some w93, none, none,
  none, none, some w787, some w82, none, none, some w584, some w326, none, none, none, none,
  none, some w992, some w86, none, some w282, some w8597, none, none, none, none, none, none,
  some w1022, some w90, some w7406, some w1055, none, none, none, none, none, none, none, some w904,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5490, none, none, some w1760, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w936
]
private def group60_pathWords17 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 508218087985, 581519448625, 662272697665,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 508216715650, 581519358610,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  581519354275, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662251407205, 700417935205, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420880425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 27181750833, 31763634737, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793174850, 31763544722,
  0, 40926265650, 45507564562, 0, 0, 0, 18630611475, 23211877395, 27180304803,
  31763540387, 36344965539, 40926265875, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 0, 41390606181, 43776116581, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 41390712950, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2023371074, 0, 0, 2844222786, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2736866663
]⟩

private def group60_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902100038175, group60_pathWords17, 3, [1, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group60_pathWords17.checked 17902100038175 = true from checked_of_cells (cells := group60_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w65, some w3299, some w3, some w30416, none, some w627, some w1472, some w485, some w13, none, none,
  some w26, some w2, some w824, none, some w624, some w453, some w527, some w12, none, none, none, none,
  none, none, some w417, some w279, none, some w3328, none, none, none, none, some w27, none,
  none, none, some w62, some w135, none, none, none, none, none, some w31, none, none,
  some w5086, some w3008, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w3572, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, none, none, none, none, some w2672, none,
  none, some w2764, none, none, none, none, none, none, some w1619, none, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1144, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12445, none, none,
  none, none, some w24084, none, none, some w2664, none, none, none, none, none, none,
  some w6399, none, none, some w10067, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w936
]
private def group60_pathWords18 : PathTable 10 := ⟨#[
  0, 153168078145, 251566449985, 298089816865, 371383182145, 0, 508219267105, 581519517985, 662303045665,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 0, 508216715650, 581519358610,
  662251595650, 728121033490, 0, 0, 0, 0, 0, 0, 508216641955,
  581519354275, 0, 726528316435, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662298593125, 701172909925, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420880425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 0, 0, 0, 0, 31763704097, 0,
  0, 43827755041, 0, 0, 0, 0, 0, 0, 31763704194,
  0, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 678843441, 0, 0, 0, 0, 2015994689,
  0, 0, 2844222785, 0, 0, 0, 0, 0, 0,
  2023371794, 0, 0, 2739234690, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2736866663
]⟩

private def group60_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902100038191, group60_pathWords18, 2, [0, 1, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group60_pathWords18.checked 17902100038191 = true from checked_of_cells (cells := group60_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w65, some w3299, some w3, none, none, none, none, some w443, some w464, none, none,
  some w26, some w2, none, none, some w624, some w453, some w527, some w50, none, none, none, some w30191,
  none, none, some w417, some w279, none, some w3328, none, none, none, none, some w27, some w344,
  none, none, some w3006, some w4209, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w3572, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w436, none, none, none, some w6913, some w2753, none, some w88,
  none, none, none, none, none, none, some w1166, some w2499, none, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w662,
  none, some w2605, none, none, none, none, none, none, none, none, none, some w2506,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w7761, none, none, none,
  some w17417, some w894, none, some w1641, none, none, none, none, none, none, some w24009, some w1295,
  none, some w2166, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17541, none, some w9183, none, none, none, none, none, none,
  none, none, none, some w3962
]
private def group60_pathWords19 : PathTable 10 := ⟨#[
  0, 153168078145, 251566449985, 298089816865, 0, 0, 0, 0, 662272697665,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 0, 508216715650, 581519358610,
  662251595650, 728121033010, 0, 0, 0, 280623589795, 0, 0, 508216641955,
  581519354275, 0, 726528316435, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 0, 662272697620, 700776408340, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420880425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15729124626, 0, 0, 0, 31760558466,
  36344773266, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  31763540387, 36344768931, 0, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 0, 45502109031, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45402379896,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 826632066, 0, 0, 0,
  1985034898, 2271559986, 0, 2844222738, 0, 0, 0, 0, 0,
  0, 1985030563, 2271559971, 0, 2844222739, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2300777831, 0, 2843874663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736871032
]⟩

private def group60_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902100038223, group60_pathWords19, 2, [1, 2, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group60_pathWords19.checked 17902100038223 = true from checked_of_cells (cells := group60_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, some w143, some w148, none, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w344,
  some w3707, some w3433, some w2920, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w3090, some w3444,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w26076, some w291, some w14, some w483, some w820, none,
  some w79, some w41, none, none, some w436, some w51, some w15, none, some w1413, some w2753, some w4613, some w1132,
  none, none, none, some w134, none, some w3528, some w2255, some w2499, some w16, some w29750, none, none,
  none, none, some w73, some w22, some w6117, none, some w1225, some w1131, none, none, none, none,
  none, some w400, some w21, none, some w282, some w588, none, none, none, none, none, none,
  some w479, some w23, none, some w6172, none, none, none, none, none, none, none, some w662,
  some w35, some w2605, none, none, none, none, none, none, none, none, some w711, some w2506,
  none, none, none, none, none, none, none, none, none, some w29161, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, some w149, none, none, none, some w25130, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w12722,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w11225
]
private def group60_pathWords20 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 508218087985, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  508168935460, 581516372260, 662252714020, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662252562550, 700436355190, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 15722903121, 18630611505, 23211909921, 27181750833, 31763634737, 0,
  40926265905, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 0, 32373937474,
  36344773266, 41390794626, 45507563826, 0, 0, 0, 18630611475, 0, 27792655635,
  31760484771, 36344768931, 40926265875, 45408019731, 0, 0, 0, 0, 23211909924,
  27793174820, 31760558372, 0, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 0, 41390606181, 43774478181, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 0, 43777271926, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41390589287, 45502109031, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 45402379896,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43777423401, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 1737073441, 0,
  0, 0, 2737337937, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2843881812, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2843881814
]⟩

private def group60_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902100038231, group60_pathWords20, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 48
  validPaths := (show group60_pathWords20.checked 17902100038231 = true from checked_of_cells (cells := group60_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w65, some w3299, some w3, none, some w529, none, none, some w443, some w464, none, none,
  some w26, some w2, none, some w600, some w624, some w453, some w527, some w50, none, none, none, some w476,
  none, none, some w417, some w279, none, some w3328, none, none, none, none, some w27, some w109,
  some w4846, some w3434, some w62, some w580, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w5353, some w4208,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w3572, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w291, some w14, none, some w2598, some w2754,
  none, some w1037, none, none, some w950, some w51, some w15, some w1224, some w1270, none, some w124, some w88,
  none, none, none, some w134, none, some w3976, some w1166, none, some w3998, some w176, none, none,
  none, none, some w787, some w82, some w6914, none, some w1116, some w920, none, none, none, none,
  none, some w146, some w86, none, some w282, some w588, none, none, none, none, none, none,
  some w159, some w90, none, some w1055, none, none, none, none, none, none, none, some w200,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w234, some w114,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17700, some w1581, none, none, none, none, none, none, none, none,
  none, some w5785
]
private def group60_pathWords21 : PathTable 10 := ⟨#[
  0, 153168078145, 251566449985, 298089816865, 0, 444690801985, 0, 0, 662272697665,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 444690797650, 508216715650, 581519358610,
  662251595650, 728121033010, 0, 0, 0, 279800416675, 0, 0, 508216641955,
  581519354275, 0, 726528316435, 0, 0, 0, 0, 371390558740, 444690797140,
  508190892820, 581517812500, 662249698900, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662251579510, 700420626550, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420880425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611505, 23211909921, 0, 31761930801, 36344863281,
  0, 45507564081, 0, 0, 13226113170, 18630613554, 23211909906, 27180378498, 32373937234,
  0, 40926265650, 45507564562, 0, 0, 0, 18630611475, 0, 27792659475,
  31763540387, 0, 39333549075, 45507564051, 0, 0, 0, 0, 23211877140,
  27793175060, 31761998612, 0, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 41390606181, 43774478181, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 0, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586920232,
  2735887992, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736018057
]⟩

private def group60_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902100038287, group60_pathWords21, 3, [7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group60_pathWords21.checked 17902100038287 = true from checked_of_cells (cells := group60_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w65, some w3299, some w3, none, some w30695, none, none, some w443, some w464, none, none,
  some w26, some w2, none, some w477, some w624, some w453, some w527, some w50, none, none, none, none,
  none, none, some w417, some w279, none, some w3328, none, none, none, none, some w27, none,
  some w3708, some w2183, some w3724, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w4036, some w3886,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w3572, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, some w3153, some w4341, some w1421,
  some w1905, some w141, none, none, some w950, some w51, some w15, some w1224, some w851, none, some w124, some w142,
  none, none, none, some w134, none, some w3152, some w1166, none, some w3998, some w93, none, none,
  none, none, some w787, some w82, some w3060, none, some w684, some w4824, none, none, none, none,
  none, some w992, some w86, none, some w282, some w588, none, none, none, none, none, none,
  some w1022, some w90, none, some w1055, none, none, none, none, none, none, none, some w904,
  some w113, some w1389, none, none, none, none, none, none, none, none, some w1002, some w1485,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24832, some w5790, none, none, none, none, none, none, none, none,
  none, some w14770
]
private def group60_pathWords22 : PathTable 10 := ⟨#[
  0, 153168078145, 251566449985, 298089816865, 0, 444572775745, 0, 0, 662272697665,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 444690813970, 508216715650, 581519358610,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  581519354275, 0, 726528316435, 0, 0, 0, 0, 371390558740, 0,
  508209758740, 581518922260, 662320939540, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662318426230, 701490174070, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420880425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 27792651585, 31763109921, 36344932641,
  41395058721, 45507564321, 0, 0, 13226113170, 18630613554, 23211909906, 27180378498, 32373953554,
  0, 40926265650, 45507564306, 0, 0, 0, 18630611475, 0, 27792643155,
  31763540387, 0, 39333549075, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 31763108372, 0, 40926261780, 43845648916, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 0, 41390606181, 43774478181, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 0, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 45400413816,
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
  0, 0, 0, 0, 0, 0, 0, 0, 2587181352,
  2837665400, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2740353065
]⟩

private def group60_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902100038415, group60_pathWords22, 3, [7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group60_pathWords22.checked 17902100038415 = true from checked_of_cells (cells := group60_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w65, some w3299, some w3, none, none, none, none, some w443, some w464, none, none,
  some w26, some w2, some w730, none, some w624, some w453, some w527, some w50, none, none, none, none,
  some w19378, none, some w417, some w279, none, some w3328, none, none, none, none, some w27, none,
  some w401, none, some w62, some w135, none, none, none, none, none, some w31, none, none,
  some w3005, some w2775, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w3572, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, none, none, none,
  none, some w1204, none, none, some w950, some w1540, some w15, some w1224, some w1312, none, some w124, some w88,
  none, none, none, some w134, some w2666, some w755, some w1166, none, some w3998, some w93, none, none,
  none, none, some w787, some w82, some w4153, some w1109, some w4816, some w4382, none, none, none, none,
  none, some w992, some w86, none, some w282, some w5290, none, none, none, none, none, none,
  some w1022, some w90, none, some w1055, none, none, none, none, none, none, none, some w904,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w12533, none,
  none, some w17883, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5229
]
private def group60_pathWords23 : PathTable 10 := ⟨#[
  0, 153168078145, 251566449985, 298089816865, 0, 0, 0, 0, 662272697665,
  700776408385, 0, 0, 251665994770, 298089816850, 361154255410, 0, 508216715650, 581519358610,
  662251595650, 728121033010, 0, 0, 0, 0, 361154226595, 0, 508216641955,
  581519354275, 0, 726528316435, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 662249698900, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662272696645, 700776407365, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420880425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 0, 0, 0,
  0, 43797407041, 0, 0, 13226113170, 17556871730, 23211909906, 27180378498, 31763544722,
  0, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22572140835, 27180304803,
  31763540387, 0, 39333549075, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 32365549140, 36946712148, 41392043540, 43798525460, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 0, 41390606181, 43797406021, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 0, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1980926371, 0, 0, 2838001171, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843881831
]⟩

private def group60_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902100039183, group60_pathWords23, 3, [2, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group60_pathWords23.checked 17902100039183 = true from checked_of_cells (cells := group60_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, none, some w143, some w148, none, some w11, none, none,
  none, some w2, none, none, some w1117, none, none, none, none, none, none, none,
  some w1252, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w401, none, some w62, some w135, none, none, none, none, none, some w4, some w4405, some w4410,
  some w3723, some w1177, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w3569, some w4655, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w73, none, some w5815, none, some w5569, some w1506, none, none, none, none,
  none, none, some w21, none, some w1709, some w1676, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w35, some w6515, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4011, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w9103, none, some w515, none, some w8428, some w3383,
  none, none, none, none, none, none, some w1139, none, some w4317, some w17930, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307, some w5229, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17773
]
private def group60_pathWords24 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 0, 508218087985, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  0, 0, 0, 0, 0, 0, 361337686435, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 0, 662249698900, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 507136016965, 581451813445, 662253830725, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662253683335, 700454283655, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909924,
  0, 31696001060, 0, 41390864420, 45507547940, 0, 0, 0, 0,
  0, 0, 32373936709, 0, 40925999685, 45507547717, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41390589287, 43778392711, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43778392713, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1444129060, 0, 2023371044, 0, 2557874980, 2844221732, 0, 0, 0,
  0, 0, 0, 2023371333, 0, 2557874757, 2843881829, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831, 2843881831,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736149545
]⟩

private def group60_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902100039191, group60_pathWords24, 2, [3, 4, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group60_pathWords24.checked 17902100039191 = true from checked_of_cells (cells := group60_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w65, some w3299, some w3, none, none, some w634, none, some w443, some w464, none, none,
  some w26, some w2, some w698, none, some w793, some w453, some w527, some w50, none, none, none, none,
  some w609, none, some w417, some w279, none, some w3328, none, none, none, none, some w27, none,
  some w72, none, some w62, some w135, none, none, none, none, none, some w31, some w4638, some w5074,
  none, some w800, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w5354, some w604, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w3572, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6092, some w291, some w14, none, none, some w1067,
  none, some w1204, none, none, some w950, some w51, some w15, some w1224, some w1312, some w1273, some w124, some w88,
  none, none, none, some w134, none, some w755, some w7353, none, some w3998, some w5872, none, none,
  none, none, some w787, some w82, some w5538, some w8531, some w584, some w1451, none, none, none, none,
  none, some w992, some w86, none, some w1288, some w1359, none, none, none, none, none, none,
  some w1022, some w90, none, some w1055, none, none, none, none, none, none, none, some w904,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w5849, some w114,
  none, none, none, none, none, none, none, none, none, some w5287, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1966, some w17771, none, none, none, none, none, none, none, none,
  none, some w12651
]
private def group60_pathWords25 : PathTable 10 := ⟨#[
  0, 153168078145, 251566449985, 298089816865, 0, 0, 517983069505, 0, 662272697665,
  700776408385, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 581519358610,
  662251595650, 728121033010, 0, 0, 0, 0, 361086028195, 0, 508216641955,
  581519354275, 0, 726528316435, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 662249698900, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 507487334725, 581474857285, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662251594375, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420880425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15728796993, 18630611505, 23211909921, 0, 0, 36946732353,
  0, 43797407041, 0, 0, 13226113170, 18630613554, 23211909906, 27180378498, 31763544722,
  36946658658, 40926265650, 45507564562, 0, 0, 0, 18630611475, 0, 27180304803,
  32365761555, 0, 39333549075, 45502321683, 0, 0, 0, 0, 23211877140,
  27793175060, 31717958420, 36342178580, 41392043604, 45507552020, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 0, 40926064965, 45507551557, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 0, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45501990247, 0,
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
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586912376,
  2736018984, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736018985
]⟩

private def group60_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902100040207, group60_pathWords25, 3, [7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group60_pathWords25.checked 17902100040207 = true from checked_of_cells (cells := group60_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w65, some w3299, some w3, none, none, some w31017, none, some w443, some w464, none, none,
  some w26, some w2, none, none, some w422, some w453, some w527, some w50, none, none, none, none,
  none, none, some w417, some w279, none, some w3328, none, none, none, none, some w27, none,
  none, none, some w62, some w135, none, none, none, none, none, some w31, some w3304, some w2310,
  some w3199, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w4206, some w604, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w3572, none, none, none, none, none, none,
  none, none, none, none, none, some w4134, some w691, some w1519, some w14, none, some w3063, some w27536,
  none, some w5594, none, none, some w950, some w51, some w15, some w1224, some w1312, some w607, some w124, some w88,
  none, none, none, some w134, some w2882, some w755, some w2889, none, some w3998, some w93, none, none,
  none, none, some w5244, some w82, some w4340, some w2676, some w4375, some w546, none, none, none, none,
  none, some w6107, some w86, none, some w564, some w5584, none, none, none, none, none, none,
  some w1022, some w90, none, some w1055, none, none, none, none, none, none, none, some w904,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w4374, some w114,
  none, none, none, none, none, none, none, none, none, some w3856, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2112, some w2873, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w11193
]
private def group60_pathWords26 : PathTable 10 := ⟨#[
  0, 153168078145, 251566449985, 298089816865, 0, 0, 516094649665, 0, 662272697665,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 0, 517983327250, 581519358610,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  581519354275, 0, 726528316435, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 507789189445, 581492613445, 662338806085, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662336443015, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420880425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10899121473, 13581641025, 18626549793, 23211909921, 0, 32365569345, 35058312513,
  0, 45502129473, 0, 0, 13226113170, 18630613554, 23211909906, 27180378498, 31763544722,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22568077155, 27180304803,
  32365430115, 0, 39333549075, 45507564563, 0, 0, 0, 0, 23146889748,
  27793175060, 31736824340, 36343288340, 41396175380, 45507555860, 0, 0, 0, 0,
  0, 26752852293, 32373940549, 0, 40926126405, 43863515461, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 0, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45501990247, 0,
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
  0, 0, 0, 0, 0, 0, 0, 2552317287, 2843874151,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2741322025
]⟩

private def group60_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902100042255, group60_pathWords26, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group60_pathWords26.checked 17902100042255 = true from checked_of_cells (cells := group60_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w143, some w148, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w135, none, none, none, none, none, some w4, some w211, none,
  some w1101, some w1680, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w483, some w820, some w7906,
  some w79, some w41, none, none, some w17, some w359, some w15, none, none, none, none, none,
  none, none, none, some w134, some w2330, none, some w248, some w324, some w16, some w445, none, none,
  none, none, some w73, some w22, none, none, some w584, some w326, none, none, none, none,
  none, some w87, some w21, some w871, some w2547, some w2126, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w4306, none, none, none, none, some w1843, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7817
]
private def group60_pathWords27 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 508218087985, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 662249698885, 700391650885, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27181750833, 31763634737, 36343814705,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 22657143315, 0,
  31763630499, 36344965539, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650213, 41392043589, 43774408261, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416071457, 0, 0,
  0, 0, 2844222497, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2737337925
]⟩

private def group60_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902100046359, group60_pathWords27, 3, [0, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group60_pathWords27.checked 17902100046359 = true from checked_of_cells (cells := group60_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w65, some w3299, some w3, none, none, none, none, some w443, some w464, none, none,
  some w26, some w2, none, some w845, some w624, some w453, some w527, some w50, none, none, none, some w1369,
  none, some w11662, some w417, some w279, none, some w3328, none, none, none, none, some w27, none,
  none, some w311, some w62, some w2134, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w3004, some w2618,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w3572, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, none, none, none,
  none, some w1204, none, none, some w950, some w51, some w15, some w1224, some w1312, none, some w124, some w88,
  none, none, none, some w134, some w14952, some w2746, some w1166, none, some w3998, some w93, none, none,
  none, none, some w787, some w82, none, some w2980, some w928, some w3549, none, none, none, none,
  none, some w992, some w86, some w958, some w4177, some w5583, none, none, none, none, none, none,
  some w1022, some w90, none, some w1055, none, none, none, none, none, none, none, some w904,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w7761, none, none, some w312,
  none, none, none, none, none, none, none, none, none, some w17351
]
private def group60_pathWords28 : PathTable 10 := ⟨#[
  0, 153168078145, 251566449985, 298089816865, 0, 0, 0, 0, 662272697665,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 434890119730, 508216715650, 581519358610,
  662251595650, 728121033010, 0, 0, 0, 298082011555, 0, 434890090915, 508216641955,
  581519354275, 0, 726528316435, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 662249698900, 728033752660, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662272676950, 700776387670, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420880425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 0, 0, 0,
  0, 43797407041, 0, 0, 13226113170, 18630613554, 23211909906, 27180378498, 31763544722,
  0, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22573230499, 27180632355,
  31763540387, 0, 39333549075, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 0, 36812453460, 41391584852, 45502002772, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36946712421, 41392042309, 43798524229, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 0, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 826632066, 0, 0, 1737073426,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1698789411
]⟩

private def group60_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902100070927, group60_pathWords28, 3, [1, 2, 5]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group60_pathWords28.checked 17902100070927 = true from checked_of_cells (cells := group60_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w65, some w6533, some w3, none, none, none, some w499, some w443, some w464, none, none,
  some w26, some w2, none, some w636, some w624, some w549, some w527, some w50, none, none, none, none,
  none, some w458, some w417, some w279, none, some w6596, none, none, none, none, some w27, none,
  none, some w97, some w62, some w135, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w4028, none, some w506,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w5628, some w411, none, none, none, none,
  none, none, none, none, none, some w3572, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6885, some w291, some w14, none, none, none,
  some w1299, some w11613, none, none, some w950, some w51, some w15, some w1224, some w1312, none, some w124, some w88,
  none, none, none, some w134, some w767, some w755, some w1166, some w5018, some w8569, some w5590, none, none,
  none, none, some w787, some w82, none, some w407, some w343, some w326, none, none, none, none,
  none, some w992, some w86, some w6476, some w282, some w929, none, none, none, none, none, none,
  some w1022, some w90, some w774, some w943, none, none, none, none, none, none, none, some w904,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w1002, some w8598,
  none, none, none, none, none, none, none, none, none, some w5859, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4118, none, some w936, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group60_pathWords29 : PathTable 10 := ⟨#[
  0, 153168078145, 251660821825, 298089816865, 0, 0, 0, 591147787585, 662272697665,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 434886056050, 508216715650, 591146538610,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 434884807075, 508216641955,
  581519354275, 0, 728038265875, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 662249698900, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 580519138390, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662251595560, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420880425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15722833217, 18630611505, 23211909921, 0, 0, 0,
  41391973697, 45502391617, 0, 0, 13226113170, 18630613554, 23211909906, 27180378498, 31763544722,
  0, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22567946659, 27180304803,
  31763540387, 36816966675, 40843498515, 45406901267, 0, 0, 0, 0, 23211877140,
  27793175060, 0, 36946736724, 41390601812, 43774408276, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36282446149, 41390606181, 45507293509, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43776304936,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776304937, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2300659047, 0, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group60_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902100103695, group60_pathWords29, 3, [6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group60_pathWords29.checked 17902100103695 = true from checked_of_cells (cells := group60_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w3861, some w3299, some w3, none, none, none, some w31246, some w443, some w4662, none, none,
  some w26, some w2, none, none, some w624, some w473, some w527, some w50, none, none, none, none,
  none, none, some w417, some w279, none, some w3328, none, none, none, none, some w27, none,
  none, none, some w62, some w1191, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w3711, some w3441, some w457,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w3440, some w411, none, none, none, none,
  none, none, none, none, none, some w3572, none, none, none, none, none, none,
  none, none, none, none, none, some w4561, some w691, some w2117, some w14, none, none, some w5017,
  some w6490, some w5589, none, none, some w950, some w51, some w15, some w1224, some w1312, none, some w1091, some w88,
  none, none, none, some w134, none, some w5531, some w1166, some w3990, some w3998, some w93, none, none,
  none, none, some w4989, some w82, none, some w2294, some w1921, some w2083, none, none, none, none,
  none, some w5253, some w86, some w3839, some w5284, some w739, none, none, none, none, none, none,
  some w5000, some w90, some w761, some w4620, none, none, none, none, none, none, none, some w904,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w1002, some w4825,
  none, none, none, none, none, none, none, none, none, some w3686, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4118, none, some w936, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group60_pathWords30 : PathTable 10 := ⟨#[
  0, 174386013505, 251566449985, 298089816865, 0, 0, 0, 560933070145, 662272697665,
  728034141505, 0, 0, 251665994770, 298089816850, 0, 0, 508216715650, 591152960530,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  581519354275, 0, 726528316435, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 580803236950, 662356235350, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662354346280, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420880425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11177256257, 13581641025, 18630289697, 23211909921, 0, 0, 36812842305,
  40839374145, 45402776897, 0, 0, 13226113170, 18630613554, 23211909906, 27180378498, 31763544722,
  0, 41397146642, 45507564562, 0, 0, 0, 18630611475, 0, 27180308595,
  31763540387, 36810544755, 39333549075, 45507564563, 0, 0, 0, 0, 23206728212,
  27793175060, 0, 36810487380, 40837019220, 45400421972, 0, 0, 0, 0,
  0, 27710267717, 32373940549, 36300202309, 41397264709, 45507354949, 0, 0, 0,
  0, 0, 0, 31047423062, 36946711638, 40922911830, 43880944726, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43879055656,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879055657, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2300659047, 0, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group60_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902100169231, group60_pathWords30, 3, [6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group60_pathWords30.checked 17902100169231 = true from checked_of_cells (cells := group60_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w65, some w3299, some w3, none, some w84, none, none, some w443, some w464, none, none,
  some w26, some w2, some w5880, some w83, some w624, some w453, some w527, some w50, none, none, none, none,
  some w4398, none, some w417, some w279, none, some w3328, none, none, none, none, some w27, none,
  none, none, some w62, some w135, none, none, none, none, none, some w31, none, some w694,
  none, some w5381, none, none, none, none, none, none, some w34, none, some w260, some w1254,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w3572, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w692, none, none, some w124, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3288, some w1055, none, none, none, none, none, none, none, none,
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
  none, some w25055
]
private def group60_pathWords31 : PathTable 10 := ⟨#[
  0, 153168078145, 251566449985, 298089816865, 0, 434991899425, 0, 0, 662272697665,
  700776408385, 0, 0, 251665994770, 298089816850, 371314633090, 434991899410, 508216715650, 581519358610,
  662251595650, 728121033010, 0, 0, 0, 0, 371314559395, 0, 508216641955,
  581519354275, 0, 726528316435, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 728033740645, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662249698390, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420880425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 27186993714, 0,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 41392043094, 45502108758, 0, 0,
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
  0, 2736027689
]⟩

private def group60_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902100300303, group60_pathWords31, 2, [1, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group60_pathWords31.checked 17902100300303 = true from checked_of_cells (cells := group60_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w65, some w3299, some w3, none, none, none, none, some w443, some w464, none, none,
  some w26, some w2, none, some w8018, some w624, some w453, some w527, some w50, none, none, none, none,
  none, some w4633, some w417, some w279, none, some w3328, none, none, none, none, some w27, some w782,
  none, none, some w62, some w135, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, none, some w6230,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w3572, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w273, none, some w303, none, none, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w82, none, none, none, some w326, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1055, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2242, none, some w312,
  none, none, none, some w2488, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9109, none, none, none, some w2802,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3135
]
private def group60_pathWords32 : PathTable 10 := ⟨#[
  0, 153168078145, 251566449985, 298089816865, 0, 0, 0, 0, 662272697665,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 443792206210, 508216715650, 581519358610,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 443792132515, 508216641955,
  581519354275, 0, 726528316435, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 662249698900, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 728033740150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420880425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18648507154, 0, 27238441746, 0,
  0, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793175060, 0, 0, 0, 43774408276, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1165531698, 0, 1737073426,
  0, 0, 0, 2844218386, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1702400532, 0, 0, 0, 2737337940, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2843874390
]⟩

private def group60_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902100562447, group60_pathWords32, 2, [1, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group60_pathWords32.checked 17902100562447 = true from checked_of_cells (cells := group60_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w65, some w3299, some w3, none, none, none, none, some w443, some w464, none, none,
  some w26, some w2, none, none, some w1111, some w453, some w527, some w50, none, none, none, some w1490,
  none, none, some w15577, some w279, none, some w3328, none, none, none, none, some w27, none,
  none, none, some w598, some w2368, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w7494, some w604, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w3572, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, none, none, none,
  none, some w1204, none, none, some w950, some w51, some w15, some w1618, some w1312, none, some w124, some w88,
  none, none, none, some w134, some w3058, some w18267, some w4780, none, some w3998, some w93, none, none,
  none, none, some w787, some w82, none, none, some w3997, some w1009, none, none, none, none,
  none, some w992, some w86, none, some w1057, some w5047, none, none, none, none, none, none,
  some w1022, some w90, some w7957, some w1055, none, none, none, none, none, none, none, some w904,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w9993, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2112
]
private def group60_pathWords33 : PathTable 10 := ⟨#[
  0, 153168078145, 251566449985, 298089816865, 0, 0, 0, 0, 662272697665,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 0, 508217039410, 581519358610,
  662251595650, 728121033010, 0, 0, 0, 298089261475, 0, 0, 508217010595,
  581519354275, 0, 726528316435, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662265427540, 726438278740, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662272296295, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420880425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 0, 0, 0,
  0, 43797407041, 0, 0, 13226113170, 18630613554, 23211909906, 27180702258, 31763544722,
  0, 40926265650, 45507564562, 0, 0, 0, 18630611475, 23211354531, 27180673443,
  31763564835, 0, 39333549075, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 0, 0, 39243511380, 43790136916, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 0, 41391589221, 45402392421, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 41392018518, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1985222802, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552317287
]⟩

private def group60_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902102135311, group60_pathWords33, 3, [1, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group60_pathWords33.checked 17902102135311 = true from checked_of_cells (cells := group60_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, none, some w148, some w38, some w11, none, none,
  some w26, some w2, some w285, none, none, some w453, some w354, some w50, none, none, none, none,
  none, none, none, some w279, none, some w0, none, none, none, none, some w27, none,
  none, none, none, some w907, none, none, none, none, none, some w31, none, none,
  none, some w32789, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w1662, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, some w1249, some w2334, none,
  some w79, some w283, none, none, some w17, some w51, some w15, some w1035, some w4581, none, some w124, some w771,
  none, none, none, some w134, some w6449, none, some w3531, some w324, some w16, some w93, none, none,
  none, none, some w787, some w82, none, none, some w1849, some w2900, none, none, none, none,
  none, some w992, some w86, none, some w28289, some w1851, none, none, none, none, none, none,
  some w1022, some w90, none, some w679, none, none, none, none, none, none, none, some w904,
  some w657, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, none,
  none, none, none, some w6872, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2069
]
private def group60_pathWords34 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 0, 581519448625, 662372242465,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 0, 581519358610,
  662372242450, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 726406821460, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 726454732645, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 27793175105, 31763634225, 0,
  40926265905, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 27793174850, 31763544210,
  0, 40926265650, 43896951826, 0, 0, 0, 18630611475, 23211877395, 0,
  31763540355, 36344965539, 40926265875, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 0, 0, 39212054100, 45402846804, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 0, 39259965285, 45400426341, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 0, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 40854701415, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 0,
  0, 0, 0, 2743559490, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2843943237
]⟩

private def group60_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902104232479, group60_pathWords34, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group60_pathWords34.checked 17902104232479 = true from checked_of_cells (cells := group60_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w1678, none, some w3, none, none, none, none, none, some w2098, none, none,
  some w26, some w2, none, none, none, some w453, some w354, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, some w344,
  none, none, none, some w19922, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w1662, none, none, none, none, none, none,
  none, none, none, none, none, some w10107, some w691, some w291, some w14, none, none, none,
  some w2893, some w19213, none, none, some w436, some w51, some w15, none, some w4581, some w2753, some w2817, some w771,
  none, none, none, some w134, none, none, some w3531, some w2499, some w123, some w93, none, none,
  none, none, some w787, some w82, some w895, none, some w18800, some w2900, none, none, none, none,
  none, some w400, some w86, none, none, some w1851, none, none, none, none, none, none,
  some w479, some w90, none, some w679, none, none, none, none, none, none, none, some w662,
  some w657, some w3175, none, none, none, none, none, none, none, none, some w711, some w2506,
  none, none, none, none, none, none, none, none, none, some w9388, none, none,
  none, none, none, none, none, none, none, none, none, some w6831, none, some w295,
  none, none, none, none, none, some w11196, none, none, none, some w1498, none, none,
  none, none, none, some w6871, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w25216
]
private def group60_pathWords35 : PathTable 10 := ⟨#[
  0, 178837218625, 0, 298089816865, 0, 0, 0, 0, 0,
  726445548865, 0, 0, 251665994770, 298089816850, 0, 0, 0, 581519358610,
  662372242450, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 0, 0, 726445548820, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11177326161, 13581641025, 18630611505, 23211909921, 0, 0, 0,
  39250781505, 45402846801, 0, 0, 15729124626, 18630613554, 23211909906, 0, 31763544210,
  36344773266, 41398265106, 43896951826, 0, 0, 0, 18630611475, 0, 0,
  31763540355, 36344768931, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 32373940564, 0, 39250781460, 45402846804, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 0, 0, 45400426341, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 0, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 40854701415, 45503092071, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 45402379896,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951081, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 596075841, 0, 1164411681, 0, 0, 0,
  0, 0, 2743559489, 0, 0, 0, 1164411666, 0, 0,
  0, 0, 0, 2743559442, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2743559444
]⟩

private def group60_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902104232527, group60_pathWords35, 3, [0, 1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group60_pathWords35.checked 17902104232527 = true from checked_of_cells (cells := group60_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, none, some w148, some w38, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w344,
  none, some w3433, some w3884, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w15742,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w10107, none, some w291, some w14, none, some w2334, none,
  some w79, some w283, none, none, some w436, some w51, some w15, none, some w1413, some w2753, some w2817, some w1132,
  none, none, none, some w134, none, some w3528, none, some w2499, some w16, some w1251, none, none,
  none, none, some w73, some w22, some w18424, none, some w1225, some w4178, none, none, none, none,
  none, some w400, some w21, none, none, some w1851, none, none, none, none, none, none,
  some w479, some w23, some w15258, some w192, none, none, none, none, none, none, none, some w662,
  some w170, some w3175, none, none, none, none, none, none, none, none, some w711, some w2506,
  none, none, none, none, none, none, none, none, none, some w9388, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w193, some w10093, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2431, some w7831,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w3961
]
private def group60_pathWords36 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 0, 581519448625, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  0, 581516372260, 662372241700, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 726458775670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11177326161, 0, 18630611505, 23211909921, 0, 31763634225, 0,
  40926265905, 43896951841, 0, 0, 15729124626, 18630613554, 23211909906, 0, 32373937474,
  36344773266, 41398265106, 45507563826, 0, 0, 0, 18630611475, 0, 27792655635,
  0, 36344768931, 40926265875, 45507563811, 0, 0, 0, 0, 23211909924,
  27793174820, 31760550180, 0, 40926253860, 43896951076, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 0, 0, 45400426341, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 39264008310, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 40853718375, 45503092071, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 45402379896,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951081, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891617, 2843944017, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557890852, 2843943252, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736088969
]⟩

private def group60_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902104232535, group60_pathWords36, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group60_pathWords36.checked 17902104232535 = true from checked_of_cells (cells := group60_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w1678, none, some w3, none, some w529, none, none, none, some w2098, none, none,
  some w26, some w2, none, some w600, none, some w453, some w354, some w50, none, none, none, some w476,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, some w109,
  none, some w3434, some w2842, some w580, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w11769,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w1662, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w291, some w14, none, some w1572, some w2754,
  some w1727, some w1037, none, none, some w950, some w51, some w15, none, some w1270, none, some w124, some w771,
  none, none, none, some w134, none, some w3976, some w3531, none, some w123, some w176, none, none,
  none, none, some w787, some w82, some w12906, none, some w1116, some w3294, none, none, none, none,
  none, some w146, some w86, none, none, some w1851, none, none, none, none, none, none,
  some w159, some w90, some w11465, some w679, none, none, none, none, none, none, none, some w200,
  some w657, some w1184, none, none, none, none, none, none, none, none, some w234, some w114,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w8396, none, none, none, some w9185,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3136
]
private def group60_pathWords37 : PathTable 10 := ⟨#[
  0, 178837218625, 0, 298089816865, 0, 444690801985, 0, 0, 0,
  726445548865, 0, 0, 251665994770, 298089816850, 0, 444690797650, 0, 581519358610,
  662372242450, 728121033010, 0, 0, 0, 279800416675, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  0, 581517812500, 662372241940, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 726474504310, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611505, 23211909921, 0, 32373941569, 36344863281,
  41398265121, 45507564081, 0, 0, 13226113170, 18630613554, 23211909906, 0, 32373937234,
  0, 40926265650, 43896951826, 0, 0, 0, 18630611475, 0, 27792659475,
  31763540355, 0, 40926265635, 45507564051, 0, 0, 0, 0, 23211877140,
  27793175060, 31761990420, 0, 40926257940, 43896951316, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 0, 45400426341, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 39279736950, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40854701415, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737040660, 0, 0, 0, 2843939412, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2843939414
]⟩

private def group60_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902104232591, group60_pathWords37, 3, [3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group60_pathWords37.checked 17902104232591 = true from checked_of_cells (cells := group60_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w1678, none, some w3, none, none, none, none, none, some w2098, none, none,
  some w26, some w2, some w730, none, none, some w453, some w354, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  some w401, none, none, some w907, none, none, none, none, none, some w31, none, none,
  none, some w11768, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w1662, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, none, none, none,
  some w2893, none, none, none, some w950, some w1540, some w15, none, some w4581, none, some w124, some w771,
  none, none, none, some w134, some w2666, none, some w3531, none, some w123, some w93, none, none,
  none, none, some w787, some w82, some w4153, some w1109, some w1849, some w13216, none, none, none, none,
  none, some w992, some w86, none, some w11464, some w1851, none, none, none, none, none, none,
  some w1022, some w90, none, some w679, none, none, none, none, none, none, none, some w904,
  some w657, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1498, some w14510, none,
  none, none, none, some w2963, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w5485, none, none, none, none, some w10081,
  none, none, none, none, none, none, none, none, none, some w2069
]
private def group60_pathWords38 : PathTable 10 := ⟨#[
  0, 178837218625, 0, 298089816865, 0, 0, 0, 0, 0,
  726445548865, 0, 0, 251665994770, 298089816850, 361154255410, 0, 0, 581519358610,
  662372242450, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 0, 726406821460, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 726445547845, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 0, 0, 0,
  39250781505, 0, 0, 0, 13226113170, 17556871730, 23211909906, 0, 31763544210,
  0, 40926265650, 43896951826, 0, 0, 0, 18630611475, 22572140835, 0,
  31763540355, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 32365549140, 36946712148, 39212054100, 45402846740, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 0, 39250780485, 45400426341, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 0, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 40854701415, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164411666, 1410758706, 0,
  0, 0, 0, 2844221746, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450717716, 0, 0, 0, 0, 2837648980, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2843943237
]⟩

private def group60_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902104233487, group60_pathWords38, 3, [1, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group60_pathWords38.checked 17902104233487 = true from checked_of_cells (cells := group60_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w30307, none, some w1558, some w148, some w38, some w11, none, none,
  none, some w2, none, none, some w1117, none, none, none, none, none, none, none,
  some w1252, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w401, none, none, some w907, none, none, none, none, none, some w4, none, some w4410,
  some w8076, some w1177, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w14, none, some w2334, some w2123,
  some w79, some w283, none, none, some w17, some w51, some w15, none, none, some w1693, some w267, some w13243,
  none, none, none, some w134, some w6893, none, some w7352, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, some w4153, some w8530, some w9361, some w1506, none, none, none, none,
  none, some w87, some w21, none, some w1709, some w13191, none, none, none, none, none, none,
  some w96, some w23, none, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w29737,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, some w17446, none, none, some w25496, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, none, none, some w12679,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6431
]
private def group60_pathWords39 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361475835745, 0, 517983061345, 581519448625, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  0, 0, 0, 0, 0, 0, 361337686435, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 0, 0, 726406821460, 0, 0, 0, 0, 0,
  444690797125, 0, 581451813445, 662372225605, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23211909921, 0, 31763634225, 36946724193,
  40926265905, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36946666818, 41398265154, 45503046978, 0, 0, 0, 18630611475, 22592124435, 0,
  32365630995, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32365549140, 36340738340, 41398264100, 45507547940, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 40925999685, 43896934981, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45403693368,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 2016560481,
  0, 0, 2837677921, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 0, 0, 2743558436, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843943271
]⟩

private def group60_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902104233495, group60_pathWords39, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group60_pathWords39.checked 17902104233495 = true from checked_of_cells (cells := group60_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w1678, none, some w3, none, none, some w634, none, none, some w2098, none, none,
  some w26, some w2, some w698, none, some w793, some w453, some w354, some w50, none, none, none, none,
  some w609, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  some w72, none, none, some w907, none, none, none, none, none, some w31, none, some w5074,
  some w3091, some w800, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w1662, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, none, none, some w1067,
  some w2893, some w5875, none, none, some w950, some w51, some w15, none, some w4581, some w1273, some w124, some w771,
  none, none, none, some w134, none, none, some w7353, none, some w123, some w93, none, none,
  none, none, some w787, some w82, some w582, some w8531, some w4818, some w1451, none, none, none, none,
  none, some w992, some w86, none, some w1288, some w5042, none, none, none, none, none, none,
  some w1022, some w90, none, some w679, none, none, none, none, none, none, none, some w904,
  some w657, some w838, none, none, none, none, none, none, none, none, some w1002, some w29743,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230, none, some w2285, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group60_pathWords40 : PathTable 10 := ⟨#[
  0, 178837218625, 0, 298089816865, 0, 0, 517983069505, 0, 0,
  726445548865, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 581519358610,
  662372242450, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 726406821460, 0, 0, 0, 0, 0,
  444690800965, 0, 581474857285, 662372229445, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 0, 0, 36946732353,
  39250781505, 45503112513, 0, 0, 13226113170, 18630613554, 23211909906, 0, 31763544210,
  36946658658, 40926265650, 43896951826, 0, 0, 0, 18630611475, 0, 0,
  32365761555, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 32373941844, 36342178580, 41398264340, 45507552020, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 0, 40926064965, 43896938821, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 0, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 40854701415, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 45405782328,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671, 0, 2843939431,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group60_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902104234511, group60_pathWords40, 3, [6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group60_pathWords40.checked 17902104234511 = true from checked_of_cells (cells := group60_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w1678, none, some w3, none, none, none, none, none, some w2098, none, none,
  some w26, some w2, none, none, some w422, some w453, some w354, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, none, none, some w907, none, none, none, none, none, some w31, none, some w2310,
  none, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w1662, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, none, some w3063, none,
  some w2893, none, none, none, some w950, some w51, some w15, none, some w4581, some w607, some w124, some w3072,
  none, none, none, some w134, some w2882, none, some w2889, none, some w123, some w93, none, none,
  none, none, some w787, some w82, some w1643, some w2676, some w1849, some w546, none, none, none, none,
  none, some w992, some w86, none, some w564, some w1274, none, none, none, none, none, none,
  some w1022, some w90, none, some w679, none, none, none, none, none, none, none, some w904,
  some w657, some w838, none, none, none, none, none, none, none, none, some w1002, some w10342,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w894, some w5779, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w12594, some w2961, none, none, none, none, none, none, none, none,
  none, some w11193
]
private def group60_pathWords41 : PathTable 10 := ⟨#[
  0, 178837218625, 0, 298089816865, 0, 0, 0, 0, 0,
  726445548865, 0, 0, 251665994770, 298089816850, 0, 0, 517983327250, 581519358610,
  662372242450, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 726406821460, 0, 0, 0, 0, 0,
  444690800965, 0, 581492613445, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 0, 32365569345, 0,
  39250781505, 0, 0, 0, 13226113170, 18630613554, 23211909906, 0, 31763544210,
  36946990098, 40926265650, 45503370258, 0, 0, 0, 18630611475, 22568077155, 0,
  32365430115, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 32365426260, 36343288340, 39212054100, 45507555860, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 0, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 0, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 40854701415, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 45400479288,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2271559986, 2553697298, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2450806328,
  2837526136, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2741322025
]⟩

private def group60_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902104236559, group60_pathWords41, 3, [1, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group60_pathWords41.checked 17902104236559 = true from checked_of_cells (cells := group60_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, some w148, some w38, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w907, none, none, none, none, none, some w4, some w211, none,
  none, some w32775, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, none, some w2334, some w7906,
  some w3681, some w283, none, none, some w17, some w359, some w15, none, none, none, some w267, none,
  none, none, none, some w134, some w2330, none, none, some w324, some w16, some w445, none, none,
  none, none, some w73, some w22, none, none, some w1849, some w2900, none, none, none, none,
  none, some w87, some w21, some w871, some w28263, some w29730, none, none, none, none, none, none,
  some w321, some w23, none, some w192, none, none, none, none, none, none, none, some w376,
  some w170, some w2000, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  some w2203, none, none, none, none, some w4552, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1990, none, none, none, none, some w25497,
  none, none, none, none, none, none, none, none, none, some w1194
]
private def group60_pathWords42 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 581519448625, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 726406821460, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 0, 726406821445, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 0, 31763634225, 36343814705,
  41398264865, 43896951841, 0, 0, 15729124674, 18916942610, 23211909906, 0, 0,
  0, 41398265154, 0, 0, 0, 0, 18630611475, 22657143315, 0,
  0, 36344965539, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 39212054100, 45402846804, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650213, 39212054085, 45402846789, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 40853718375, 45503030375, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 1416069921, 0, 0,
  0, 0, 2743559201, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450717476, 0, 0, 0, 0, 2837677924, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2843939397
]⟩

private def group60_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902104240663, group60_pathWords42, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group60_pathWords42.checked 17902104240663 = true from checked_of_cells (cells := group60_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w30559, none, some w148, some w38, some w11, none, none,
  none, some w2, none, none, none, some w745, none, some w4213, none, none, none, none,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w311, none, some w2622, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w3564, some w3442, some w789,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w32796, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w26017, some w291, some w14, none, some w2334, none,
  some w79, some w283, none, none, some w17, some w51, some w15, none, none, none, some w5840, none,
  none, none, none, some w134, some w1741, some w5532, none, some w4594, some w16, some w4827, none, none,
  none, none, some w73, some w22, none, some w2980, some w3999, some w4014, none, none, none, none,
  none, some w87, some w21, some w5263, some w5572, some w1241, none, none, none, none, none, none,
  some w96, some w23, some w1200, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w28292, some w37,
  none, none, none, none, none, none, none, none, none, some w4012, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2657, some w2658, none, some w1308, none, none, none, none,
  none, none, none, some w7265, none, some w351, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group60_pathWords43 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434909100145, 0, 581519448625, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 728048821570, 0, 0, 0, 0, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 0, 728049481300, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 580150436950, 662371902550, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726459117880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15185761905, 18630611505, 23211909921, 0, 31763634225, 0,
  40926265905, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 40854054210, 0, 0, 0, 0, 18630611475, 22583675299, 27181811475,
  0, 36813760275, 40926265875, 45403694867, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36812453460, 40854713940, 45402388052, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36259402309, 41398243909, 45507228229, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40920884310, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 39264350520, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43779511337, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2016486486, 2266178646, 0, 2843944022, 0,
  0, 0, 0, 0, 0, 0, 2199012711, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group60_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902104265239, group60_pathWords43, 3, [5, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group60_pathWords43.checked 17902104265239 = true from checked_of_cells (cells := group60_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w1678, none, some w3, none, none, none, some w499, none, some w3097, none, none,
  some w26, some w2, none, some w636, none, some w549, some w354, some w50, none, none, none, none,
  none, some w458, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, some w814, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w4028, some w2185, some w506,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w32801, none, none, none, none,
  none, none, none, none, none, some w1662, none, none, none, none, none, none,
  none, none, none, none, none, none, some w26018, some w291, some w14, none, none, none,
  some w5024, none, none, none, some w950, some w51, some w15, none, some w4581, none, some w124, some w771,
  none, none, none, some w134, some w767, none, some w3531, some w5018, some w123, some w5590, none, none,
  none, none, some w787, some w82, none, some w407, some w1766, some w1951, none, none, none, none,
  none, some w992, some w86, some w6476, some w3289, some w929, none, none, none, none, none, none,
  some w1022, some w90, some w774, some w679, none, none, none, none, none, none, none, some w904,
  some w657, some w838, none, none, none, none, none, none, none, none, some w28296, some w114,
  none, none, none, none, none, none, none, none, none, some w5859, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5773, some w1866, none, some w1738, none, none, none, none,
  none, none, none, some w10012, none, some w936, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group60_pathWords44 : PathTable 10 := ⟨#[
  0, 178837218625, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  728049870145, 0, 0, 251665994770, 298089816850, 0, 434886056050, 0, 591146538610,
  662372242450, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 728048498260, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 580519138390, 662371963990, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726510420280, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15185962305, 18630611505, 23211909921, 0, 0, 0,
  40855102785, 0, 0, 0, 13226113170, 18630613554, 23211909906, 0, 31763544210,
  0, 40926265650, 43896951826, 0, 0, 0, 18630611475, 22567946659, 0,
  31763540355, 36816966675, 40926265635, 45406901267, 0, 0, 0, 0, 23211877140,
  27793175060, 0, 36946736724, 40853730900, 45503116884, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36282446149, 41398247749, 45507293509, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 40921928790, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 40854701415, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39315652920, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776304937, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2016547926, 2267223126, 0, 2837648470, 0,
  0, 0, 0, 0, 0, 0, 2199995751, 0, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group60_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902104297999, group60_pathWords44, 3, [5, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 43
  validPaths := (show group60_pathWords44.checked 17902104297999 = true from checked_of_cells (cells := group60_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w1678, none, some w3, none, none, none, none, none, some w2098, none, none,
  some w26, some w2, none, none, none, some w473, some w354, some w3451, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, none, none, some w907, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w3711, none, some w457,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w32777, none, none, none, none,
  none, none, none, none, none, some w1662, none, none, none, none, none, none,
  none, none, none, none, none, some w25868, some w691, some w5519, some w14, none, none, some w5017,
  some w2893, some w5589, none, none, some w950, some w51, some w15, some w5804, some w4581, none, some w4601, some w771,
  none, none, none, some w134, none, some w5531, some w3531, some w3990, some w123, some w93, none, none,
  none, none, some w26464, some w82, none, some w2294, some w1849, some w2083, none, none, none, none,
  none, some w26805, some w86, some w3839, none, some w739, none, none, none, none, none, none,
  some w27074, some w90, some w761, some w679, none, none, none, none, none, none, none, some w904,
  some w657, some w838, none, none, none, none, none, none, none, none, some w28276, some w114,
  none, none, none, none, none, none, none, none, none, some w3686, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5773, some w3261, none, some w1738, none, none, none, none,
  none, none, none, some w10012, none, some w936, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group60_pathWords45 : PathTable 10 := ⟨#[
  0, 178837218625, 0, 298089816865, 0, 0, 0, 0, 0,
  726445548865, 0, 0, 251665994770, 298089816850, 0, 0, 0, 591152960530,
  662372242450, 728055043090, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 726406821460, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 580803236950, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726407669560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11143701825, 13581641025, 18630281505, 23211909921, 0, 0, 36812842305,
  39250781505, 45402776897, 0, 0, 13226113170, 18630613554, 23211909906, 27180365970, 31763544210,
  0, 40860275730, 43896951826, 0, 0, 0, 18630611475, 0, 27180308595,
  31763540355, 36810544755, 40926265635, 45507564563, 0, 0, 0, 0, 23206597140,
  27793175060, 0, 36810487380, 39212054100, 45400421972, 0, 0, 0, 0,
  0, 27708170565, 32373940549, 36300202309, 0, 45507354949, 0, 0, 0,
  0, 0, 0, 31013868630, 36946711638, 40922911830, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 40854701415, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39212902200, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879055657, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2016547926, 2268206166, 0, 2837648470, 0,
  0, 0, 0, 0, 0, 0, 2199995751, 0, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group60_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902104363535, group60_pathWords45, 3, [5, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group60_pathWords45.checked 17902104363535 = true from checked_of_cells (cells := group60_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w1678, none, some w3, none, some w84, none, none, none, some w2098, none, none,
  some w26, some w2, none, some w83, none, some w453, some w354, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, none, none, some w907, none, none, none, none, none, some w31, none, some w694,
  none, some w4439, none, none, none, none, none, none, some w34, none, none, some w6226,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w1662, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w202, some w3149, none, none,
  some w2893, none, none, none, some w950, some w51, some w203, some w692, some w4581, none, some w124, some w771,
  none, none, none, some w134, some w18200, some w1311, some w3531, none, some w123, some w93, none, none,
  none, none, some w787, some w82, none, none, some w1849, some w2900, none, none, none, none,
  none, some w992, some w86, some w7369, some w7393, some w7425, none, none, none, none, none, none,
  some w1022, some w90, some w7934, some w679, none, none, none, none, none, none, none, some w904,
  some w657, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6390,
  none, none, none, some w4325, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1738
]
private def group60_pathWords46 : PathTable 10 := ⟨#[
  0, 178837218625, 0, 298089816865, 0, 434991899425, 0, 0, 0,
  726445548865, 0, 0, 251665994770, 298089816850, 0, 434991899410, 0, 581519358610,
  662372242450, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 726406821460, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 728049469285, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 726406820950, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 22675039009, 27186991665, 0, 0,
  39250781505, 0, 0, 0, 13226113170, 18630613554, 22675038994, 27186993714, 31763544210,
  0, 40926265650, 43896951826, 0, 0, 0, 18630611475, 23207160195, 27186991635,
  31763540355, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 0, 0, 39212054100, 45402846804, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36812441445, 40854701925, 45400426309, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 39212053590, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 40854701415, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1699185426,
  0, 0, 0, 2844213554, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2837648470
]⟩

private def group60_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902104494607, group60_pathWords46, 3, [1, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group60_pathWords46.checked 17902104494607 = true from checked_of_cells (cells := group60_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w1678, none, some w3, none, none, none, none, none, some w2098, none, none,
  some w26, some w2, none, none, none, some w453, some w354, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, some w782,
  none, none, none, some w907, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, none, some w10477,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w1662, none, none, none, none, none, none,
  none, none, none, none, none, some w25878, some w691, some w274, some w14, some w302, none, none,
  some w2893, some w29729, none, none, some w1477, some w273, some w15, some w303, some w4581, some w6928, some w11530, some w771,
  none, none, none, some w134, none, some w26827, some w3531, some w12980, some w123, some w93, none, none,
  none, none, some w1582, some w82, none, none, some w1849, some w2900, none, none, none, none,
  none, some w992, some w86, none, none, some w1851, none, none, none, none, none, none,
  some w1022, some w90, some w15282, some w679, none, none, none, none, none, none, none, some w1552,
  some w657, some w11615, none, none, none, none, none, none, none, none, some w1745, some w5867,
  none, none, none, none, none, none, none, none, none, some w29365, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w894, some w398, some w10072, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24532, some w5502, none, none, none, none, none, none, none, none,
  none, some w6074
]
private def group60_pathWords47 : PathTable 10 := ⟨#[
  0, 178837218625, 0, 298089816865, 0, 0, 0, 0, 0,
  726445548865, 0, 0, 251665994770, 298089816850, 0, 0, 0, 581519358610,
  662372242450, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 0, 726406821460, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 728049468790, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11177325889, 13581641025, 18648507169, 23211909921, 27238441761, 0, 0,
  39250781505, 45402846529, 0, 0, 15729120274, 18648507154, 23211909906, 27238441746, 31763544210,
  36326947474, 41398260754, 43896951826, 0, 0, 0, 18630611475, 0, 27737008515,
  31763540355, 36326943139, 40926265635, 45507564563, 0, 0, 0, 0, 23498207764,
  27793175060, 0, 0, 39212054100, 45402846804, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 0, 0, 45400426341, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 40854701430, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 40854701415, 45503091799, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 45402375544,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896881449, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2271559986, 2557891602, 2743555090, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2452702584,
  2736866680, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736019337
]⟩

private def group60_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902104756751, group60_pathWords47, 3, [1, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group60_pathWords47.checked 17902104756751 = true from checked_of_cells (cells := group60_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w1678, some w3299, some w3, none, none, none, none, some w443, some w2098, none, none,
  some w26, some w2, none, none, some w624, some w453, some w354, some w50, none, none, none, none,
  none, none, some w417, some w279, none, some w3328, none, none, none, none, some w27, none,
  none, none, some w62, some w907, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w2564, some w408, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w1662, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, none, none, none,
  some w2893, some w1204, none, none, some w950, some w51, some w15, some w1224, some w4581, none, some w124, some w771,
  none, none, none, some w134, none, some w755, some w3531, none, some w3998, some w93, none, none,
  none, none, some w787, some w82, none, none, some w584, some w326, none, none, none, none,
  none, some w992, some w86, none, some w282, some w1851, none, none, none, none, none, none,
  some w1022, some w90, some w2987, some w679, none, none, none, none, none, none, none, some w904,
  some w657, some w5862, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5772, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2112
]
private def group60_pathWords48 : PathTable 10 := ⟨#[
  0, 178837218625, 251566449985, 298089816865, 0, 0, 0, 0, 662272697665,
  726445548865, 0, 0, 251665994770, 298089816850, 0, 0, 508216715650, 581519358610,
  662372242450, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  581519354275, 0, 726528316435, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 726406821460, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662366668135, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 0, 0, 0,
  39250781505, 43797407041, 0, 0, 13226113170, 18630613554, 23211909906, 27180378498, 31763544210,
  0, 40926265650, 43896951826, 0, 0, 0, 18630611475, 0, 27180304803,
  31763540355, 0, 39333549075, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 0, 41390606181, 45400426341, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 41397916758, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 40854701415, 43891377511, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1985221506, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552317287
]⟩

private def group60_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902108426767, group60_pathWords48, 3, [1, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group60_pathWords48.checked 17902108426767 = true from checked_of_cells (cells := group60_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w11650, none, some w132, some w1472, none, some w13, none, none,
  some w26, some w2, some w824, none, some w131, some w453, none, some w12, none, none, none, none,
  some w2687, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, none, none, some w135, none, none, none, none, none, some w31, none, none,
  some w650, some w4866, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1679, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w2072, some w291, some w14, some w245, some w2672, none,
  some w80, some w449, none, none, some w950, some w51, some w15, some w258, some w708, some w2977, some w85, some w88,
  none, none, none, some w134, some w6898, some w5535, some w1742, none, some w123, some w93, none, none,
  none, none, some w787, some w82, none, none, none, some w474, none, none, none, none,
  none, some w992, some w86, none, some w9333, some w1542, none, none, none, none, none, none,
  some w1022, some w90, some w1873, some w3412, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6847, none, none, some w2664, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w936
]
private def group60_pathWords49 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 371384887585, 0, 508224447265, 581519517985, 0,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 0, 508224447250, 581519358610,
  0, 728121033490, 0, 0, 0, 0, 371384723875, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 726438020965, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700391638375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 14049315105, 18630611505, 23211909921, 27188110113, 31763704097, 0,
  40926266145, 45507564593, 0, 0, 13226113170, 18630613554, 23211909906, 27188110098, 31764027954,
  36344969874, 40926266130, 45507564562, 0, 0, 0, 18630611475, 23211876675, 27787340195,
  31764025875, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 0, 39243253605, 43789879141, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 41391573110, 43774477398, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985251617,
  0, 0, 2844222785, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2736866663
]⟩

private def group60_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902112621103, group60_pathWords49, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group60_pathWords49.checked 17902112621103 = true from checked_of_cells (cells := group60_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w132, some w1472, none, some w13, none, none,
  none, some w2, none, none, some w131, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, none, none,
  some w196, some w13477, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w1679, none, none,
  none, none, none, none, none, none, some w8, some w1804, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w2072, some w291, some w14, some w245, some w2672, none,
  some w80, some w41, none, none, some w17, some w51, some w15, some w258, some w708, some w2977, some w85, some w204,
  none, none, none, some w134, some w4990, none, some w1742, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, none, some w474, none, none, none, none,
  none, some w87, some w21, none, some w1484, some w734, none, none, none, none, none, none,
  some w96, some w23, some w882, some w3412, none, none, none, none, none, none, none, some w115,
  some w35, some w2549, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w24028, none, none, some w1760, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group60_pathWords50 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 508224447265, 581519517985, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 726406563685, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700391638375, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726406551160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 14049315105, 18630611505, 23211909921, 27188110113, 31763704097, 0,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27188110098, 31764027954,
  36344969874, 40926266130, 45507564594, 0, 0, 0, 18630611475, 23211551139, 0,
  31764025875, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590070, 43774477398, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45400409447, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1985231506, 0, 0, 2844222786, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group60_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902112621111, group60_pathWords50, 3, [1, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group60_pathWords50.checked 17902112621111 = true from checked_of_cells (cells := group60_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w132, none, none, some w464, none, none,
  some w26, some w2, some w4399, some w30701, some w131, some w453, none, some w50, none, none, none, some w30250,
  some w2687, some w30700, none, some w279, none, some w56, none, none, none, none, some w27, some w344,
  some w10408, none, some w10450, some w4209, none, none, none, none, none, some w31, none, none,
  some w650, some w4866, none, none, none, none, none, none, some w34, none, some w8728, some w32783,
  none, none, none, none, none, none, none, some w39, none, some w32557, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w51, none, none, some w708, none, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w895, none, none, some w474, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w838, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23586, none, none,
  some w24011, none, none, some w1641, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w1685, none, none, some w3521,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w14805
]
private def group60_pathWords51 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 508224447265, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 371384728210, 444601547410, 508224447250, 581519358610,
  0, 728121033010, 0, 0, 0, 311222675875, 371384723875, 444601543075, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  508167432580, 0, 662265227140, 700776408340, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 726438020965, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265219190, 726438070390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700776191335, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18630613554, 0, 0, 31764027954,
  0, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 32373940564, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1215713586, 0, 0,
  1985038482, 0, 0, 2844222738, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371284, 0, 0, 2844222740, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2837648743
]⟩

private def group60_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902112621135, group60_pathWords51, 2, [1, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group60_pathWords51.checked 17902112621135 = true from checked_of_cells (cells := group60_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3180, some w30702, some w132, some w148, none, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w3186, none, some w3439, some w135, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, some w3198, none,
  none, none, none, none, none, none, none, some w6, none, some w1679, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w291, some w14, some w245, some w3660, some w2754,
  some w79, some w41, none, none, some w17, some w51, some w15, some w258, some w708, none, none, none,
  none, none, none, some w134, some w4990, some w26855, some w1742, some w324, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, none, some w8584, some w474, none, none, none, none,
  none, some w146, some w21, none, some w1484, some w734, none, none, none, none, none, none,
  some w159, some w23, some w882, some w3412, none, none, none, none, none, none, none, some w200,
  some w35, some w4823, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6847, none, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w14843
]
private def group60_pathWords52 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371384818225, 444601637425, 508224447265, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  508183161220, 0, 662249498500, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249490550, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700391638375, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611505, 23211909921, 27188110113, 31764025905, 36344863281,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27188110098, 31764027954,
  0, 0, 0, 0, 0, 0, 18630611475, 23211551139, 27787602339,
  31764025875, 36344965539, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 0, 41391843204, 43798525524, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390590070, 43774477398, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43798512999, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985251617,
  0, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2844009831
]⟩

private def group60_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902112621207, group60_pathWords52, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group60_pathWords52.checked 17902112621207 = true from checked_of_cells (cells := group60_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w19493, some w132, none, none, some w464, none, none,
  some w26, some w2, some w4399, some w477, some w131, some w453, some w7010, some w50, none, none, none, none,
  some w2687, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, some w2183, none, some w397, none, none, none, none, none, some w19492, none, none,
  some w650, some w4866, none, none, none, none, none, none, some w19567, none, none, some w15739,
  none, none, none, none, none, none, none, some w19620, none, some w11780, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w19881, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, some w245, some w18471, some w1421,
  some w18798, some w141, none, none, some w950, some w51, some w15, some w258, some w851, none, some w124, some w142,
  none, none, none, some w134, none, some w3152, some w1742, none, some w123, some w93, none, none,
  none, none, some w787, some w82, some w3060, none, some w684, some w1276, none, none, none, none,
  none, some w992, some w18470, none, some w9333, some w1542, none, none, none, none, none, none,
  some w1022, some w18550, some w1873, some w13249, none, none, none, none, none, none, none, some w904,
  some w11474, some w13250, none, none, none, none, none, none, none, none, some w1002, some w1485,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w8405, none, none, some w14840, none, none, none, none,
  none, none, none, none, none, some w7293
]
private def group60_pathWords53 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444601706785, 508224447265, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 371384728210, 444690813970, 508224447250, 581519358610,
  662320940050, 728121033010, 0, 0, 0, 0, 371384723875, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 581518922260, 0, 728121029140, 0, 0, 0, 0, 0,
  444597443125, 0, 0, 662265169765, 726438020965, 0, 0, 0, 0,
  0, 0, 516489323350, 0, 0, 726406613110, 0, 0, 0,
  0, 0, 0, 0, 567247779175, 0, 728065258855, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701530390825,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 27188110113, 32284846369, 36344932641,
  39247575105, 45507564321, 0, 0, 13226113170, 18630613554, 23211909906, 27188110098, 32373953554,
  0, 40926265650, 45507564306, 0, 0, 0, 18630611475, 0, 27792643155,
  31764025875, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 31763108372, 0, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27792650565, 32280582709, 0, 39243253605, 43789879141, 0, 0, 0,
  0, 0, 0, 32365548630, 35452986198, 41391573110, 45504078678, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 40870491495, 45504083303, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2022839126, 0, 0, 2844005206, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2837525863
]⟩

private def group60_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902112621327, group60_pathWords53, 3, [5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group60_pathWords53.checked 17902112621327 = true from checked_of_cells (cells := group60_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3180, some w100, some w132, some w148, some w2466, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, none, some w15739,
  none, none, none, none, none, none, none, some w6, none, some w1833, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w14, some w245, some w281, some w1421,
  some w79, some w141, none, none, some w17, some w51, some w15, some w258, some w708, none, some w6947, some w142,
  none, none, none, some w134, some w4990, none, some w1742, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, some w27192, some w1996, some w162, some w365, none, none, none, none,
  none, some w26854, some w21, none, some w1484, some w734, none, none, none, none, none, none,
  some w27309, some w23, some w882, some w3297, none, none, none, none, none, none, none, some w27567,
  some w2984, some w4626, none, none, none, none, none, none, none, none, some w140, some w1485,
  none, none, none, none, none, none, none, none, none, some w29322, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w11090, some w6847, none, none, some w3053, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w12545, none, none, some w10095, none, none, none, none,
  none, none, none, none, none, some w7293
]
private def group60_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371384818225, 444690813985, 508224447265, 581519448625, 662320940065,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 726406613110, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728066241895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23211909921, 27188110113, 32373953569, 36344932641,
  40926265905, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27188110098, 31764027954,
  0, 41395058754, 45507564306, 0, 0, 0, 18630611475, 23211551139, 0,
  31764025875, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 31762491780, 36344932644, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27787434549, 32373936709, 0, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32282092374, 36946650198, 41390590070, 45504140118, 0, 0,
  0, 0, 0, 0, 0, 35477140839, 40871474535, 45504148839, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43845649449, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1736725281, 1985251617,
  0, 0, 2844021537, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2017596246, 0, 0, 2844009302, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2837525863
]⟩

private def group60_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902112621335, group60_pathWords54, 3, [0, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group60_pathWords54.checked 17902112621335 = true from checked_of_cells (cells := group60_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w132, none, none, some w464, none, none,
  some w26, some w2, some w730, none, some w131, some w453, none, some w50, none, none, none, none,
  some w2687, none, some w19569, some w279, none, some w56, none, none, none, none, some w27, none,
  some w401, none, none, some w135, none, none, none, none, none, some w31, some w13335, none,
  some w11747, some w2775, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w10451, some w1679, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w10110, none, none, none, some w15072, some w27571, none, some w88,
  none, none, none, none, none, none, some w1742, some w27570, none, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w904,
  none, some w29277, none, none, none, none, none, none, none, none, none, some w29719,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2202, none, none, none,
  some w14590, some w894, none, some w25703, none, none, none, none, none, none, some w17449, some w1295,
  none, some w25704, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2527, none, some w936, none, none, none, none, none, none,
  none, none, none, some w25100
]
private def group60_pathWords55 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 508224447265, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 361154255410, 0, 508224447250, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 371384723875, 0, 516560071075,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 507111970885, 0, 662265296965, 700776407365, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265287815, 700391638375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15728924178, 0, 0, 0, 31696919090,
  35523738258, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  31764025875, 35523733923, 0, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 0, 43798511975, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45402383688,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070226, 0, 0, 0,
  2017812786, 2271559986, 0, 2844022290, 0, 0, 0, 0, 0,
  0, 2017812771, 2271559971, 0, 2844022291, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309169511, 0, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736874824
]⟩

private def group60_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902112622095, group60_pathWords55, 2, [1, 2, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group60_pathWords55.checked 17902112622095 = true from checked_of_cells (cells := group60_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3180, none, some w132, some w148, none, some w11, none, none,
  none, some w2, some w30346, none, some w131, none, none, none, none, none, none, none,
  some w30345, none, some w19569, none, none, some w0, none, none, none, none, some w7, none,
  some w401, none, none, some w135, none, none, none, none, none, some w4, some w13335, some w4410,
  some w11747, some w1177, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w10451, some w1679, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w14, none, some w3660, none,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w73, none, some w4153, none, none, some w1506, none, none, none, none,
  none, none, some w21, none, none, some w1676, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w15485, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  some w1702, none, some w6847, none, none, some w25113, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w9103, none, some w515, none, none, some w3383,
  none, none, none, none, none, none, some w1139, none, none, some w25065, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w25699
]
private def group60_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371384818225, 0, 508224447265, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 363048549010, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 363048544675, 0, 516560071075,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 507111970885, 581451813445, 662265296965, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662265287815, 700391638375, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23211909921, 0, 31764025905, 0,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909924,
  0, 32365549140, 0, 0, 45507547940, 0, 0, 0, 0,
  0, 0, 32373936709, 0, 0, 45507547717, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45504147815, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 1418306337, 0, 1985251617,
  0, 0, 2737080161, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1444129060, 0, 2023371044, 0, 0, 2844221732, 0, 0, 0,
  0, 0, 0, 2023371333, 0, 0, 2736158789, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2844008807
]⟩

private def group60_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902112622103, group60_pathWords56, 2, [0, 3, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group60_pathWords56.checked 17902112622103 = true from checked_of_cells (cells := group60_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w19390, none, some w132, none, none, some w464, none, none,
  some w26, some w2, some w698, none, some w131, some w453, none, some w50, none, none, none, none,
  some w2687, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  some w72, none, none, some w135, none, none, none, none, none, some w31, some w2455, some w5074,
  some w2226, some w800, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w2464, some w1679, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w86, some w27564, none, some w1359, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w27565,
  none, some w9405, none, none, none, none, none, none, none, none, none, some w114,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w8406, some w1686, none, some w17788, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230, none, some w12725, none, none, none, none, none, none,
  none, none, none, some w17763
]
private def group60_pathWords57 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 363048639025, 0, 508224447265, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 361107130210, 0, 508224447250, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 371384723875, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 507363629125, 581474857285, 662249568325, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662249559175, 700391638375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373940549, 35454095973, 0, 45507551557, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 35454095975, 0, 45504082535, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2022846789, 2309169477, 0, 2737207365, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671, 0, 2844004967,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735891784
]⟩

private def group60_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902112623119, group60_pathWords57, 2, [4, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group60_pathWords57.checked 17902112623119 = true from checked_of_cells (cells := group60_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3180, none, some w132, some w148, none, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w135, none, none, none, none, none, some w4, some w2455, none,
  some w2226, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w2464, some w1679, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w2966, some w3386, some w291, some w14, some w245, some w3660, some w15152,
  some w79, some w41, none, none, some w17, some w51, some w15, some w258, some w708, none, none, none,
  none, none, none, some w134, some w4990, none, some w1742, some w324, some w16, some w3298, none, none,
  none, none, some w73, some w22, some w582, some w266, some w4609, some w474, none, none, none, none,
  none, some w87, some w21, none, some w5850, some w4820, none, none, none, none, none, none,
  some w96, some w23, some w882, some w3412, none, none, none, none, none, none, none, some w115,
  some w35, some w4823, none, none, none, none, none, none, none, none, some w3165, some w37,
  none, none, none, none, none, none, none, none, none, some w3171, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6847, none, none, some w12727, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group60_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371384818225, 0, 508224447265, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 507363629125, 0, 662249568325, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249559175, 700391638375, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10289191473, 15728924193, 18630611505, 23211909921, 27188110113, 31764025905, 35523828273,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27188110098, 31764027954,
  0, 0, 0, 0, 0, 0, 18630611475, 23211551139, 0,
  31764025875, 36344965539, 40926265875, 45504356883, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 41390598020, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41391913029, 43774277701, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590070, 43774477398, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43798512999, 0,
  0, 0, 0, 0, 0, 0, 0, 41390597448, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774268553, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985251617,
  0, 0, 2844022305, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group60_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902112623127, group60_pathWords58, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group60_pathWords58.checked 17902112623127 = true from checked_of_cells (cells := group60_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w19391, none, some w132, none, none, some w464, none, none,
  some w26, some w2, some w4399, none, some w131, some w453, none, some w50, none, none, none, none,
  some w2687, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, none, none, some w135, none, none, none, none, none, some w31, some w31026, some w2310,
  some w650, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1679, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w15, none, some w7337, some w607, none, some w1749,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w86, some w27561, none, some w1274, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w27562,
  none, some w11618, none, none, none, none, none, none, none, none, none, some w19207,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6045, none,
  some w8404, some w894, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w8406, some w4970, none, some w11183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4118, none, some w14841, none, none, none, none, none, none,
  none, none, none, some w25491
]
private def group60_pathWords59 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 363048708385, 0, 508224447265, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 371384728210, 0, 508224447250, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 371384723875, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 516489323365, 581492613445, 662265169765, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700391638375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 23211909906, 0, 31736824850,
  36946990098, 0, 45504357138, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373940549, 35452986213, 0, 45507555653, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 35452986215, 0, 45504078695, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45400417608,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1418158866, 0,
  2017813266, 2271559986, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2022846789, 2271420741, 0, 2735904837, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2300659047, 0, 2844005223,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837669192
]⟩

private def group60_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902112625167, group60_pathWords59, 2, [1, 4, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group60_pathWords59.checked 17902112625167 = true from checked_of_cells (cells := group60_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w19391, none, some w132, some w148, none, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, none, none,
  some w196, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w1679, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w26268, some w14, some w245, some w4150, some w188,
  some w4615, some w1750, none, none, some w17, some w51, some w15, some w258, some w708, none, none, some w1749,
  none, none, none, some w134, some w4990, none, some w1742, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1643, none, none, some w165, none, none, none, none,
  none, some w87, some w21, some w1872, some w160, some w475, none, none, none, none, none, none,
  some w96, some w23, some w882, some w3412, none, none, none, none, none, none, none, some w115,
  some w35, some w1796, none, none, none, none, none, none, none, none, some w140, some w19207,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  some w3952, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w23703, none, none, none, none, some w1051,
  none, none, none, none, none, none, none, none, none, some w11183
]
private def group60_pathWords60 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 363048708385, 0, 508224447265, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700391638375, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 19451324705, 23211909921, 27188110113, 31736824865, 36946990113,
  41396175905, 45504357153, 0, 0, 15729124674, 18630613554, 23211909906, 27188110098, 31764027954,
  0, 0, 45504357138, 0, 0, 0, 18630611475, 23211551139, 0,
  31764025875, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32365426260, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36343288389, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590070, 43774477398, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45504140135, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45400417608,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 1418158881, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1446062468, 0, 0, 0, 0, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2735904837
]⟩

private def group60_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902112625175, group60_pathWords60, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group60_pathWords60.checked 17902112625175 = true from checked_of_cells (cells := group60_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w132, some w148, none, some w11, none, none,
  none, some w2, some w136, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, some w211, none,
  some w196, some w1680, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w1679, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w2440, some w245, some w2670, some w7906,
  some w79, some w41, none, none, some w17, some w359, some w2536, some w258, some w2669, none, none, none,
  none, none, none, some w134, some w2330, none, some w1742, some w324, some w16, some w445, none, none,
  none, none, some w73, some w22, none, none, none, some w474, none, none, none, none,
  none, some w87, some w21, some w871, some w1484, some w3069, none, none, none, none, none, none,
  some w321, some w23, some w882, some w3412, none, none, none, none, none, none, none, some w376,
  some w35, some w29146, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1702, none, some w6847, none, none, some w1843, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1139, none, none, some w11183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w25145
]
private def group60_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 508224447265, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 662249441125, 700391650885, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700391638375, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23161578273, 27188110113, 31751512865, 36343814705,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 23161578258, 27188110098, 31751512850,
  0, 0, 0, 0, 0, 0, 18630611475, 22657143315, 0,
  31764025875, 36344965539, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650213, 41391785829, 43798525509, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 41390590070, 43774477398, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 43774477415, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1418306337, 0, 1985251617,
  0, 0, 2844222497, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333, 0, 0, 2735904837, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2737407079
]⟩

private def group60_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902112629271, group60_pathWords61, 3, [0, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 40
  validPaths := (show group60_pathWords61.checked 17902112629271 = true from checked_of_cells (cells := group60_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w132, none, none, some w464, none, none,
  some w26, some w2, some w10384, some w845, some w131, some w453, none, some w50, none, none, none, none,
  some w2687, some w15550, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, some w311, none, some w135, none, none, none, none, none, some w31, none, none,
  some w650, some w19878, none, none, none, none, none, none, some w34, none, some w5909, some w2618,
  none, none, none, none, none, none, none, some w39, none, some w1679, none, none,
  none, none, none, none, none, none, some w5358, some w15741, none, none, none, none,
  none, none, none, none, none, some w5369, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, some w245, some w3660, none,
  none, none, none, none, some w18030, some w51, some w15, some w258, some w708, none, some w124, some w88,
  none, none, none, some w134, some w18195, some w2746, some w1742, none, some w123, some w93, none, none,
  none, none, some w787, some w82, none, some w2980, some w928, some w4014, none, none, none, none,
  none, some w992, some w86, some w958, some w7956, some w5583, none, none, none, none, none, none,
  some w1022, some w90, some w18796, some w9382, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w15257, some w5861,
  none, none, none, none, none, none, none, none, none, some w9378, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5775, none, none, some w1738, none, none, none, none,
  none, none, none, none, none, some w25144
]
private def group60_pathWords62 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 508224447265, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 371267770930, 434890119730, 508224447250, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 371384723875, 435007072675, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 700776191845, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265365590, 700776387670, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700391638375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265357640, 726438208840, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700641072265,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 27188110113, 31764025905, 0,
  0, 0, 0, 0, 13277415570, 18630613554, 23211909906, 27188110098, 31764027954,
  0, 40926265650, 45507564562, 0, 0, 0, 18630611475, 23204235555, 27180632355,
  31764025875, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 0, 36812453460, 41391584852, 45402388052, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36946712421, 41391585349, 43798524229, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 39243449430, 43790074966, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243441480, 43790067016,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43779511433, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2022839382, 0, 0, 2837648470, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2737406999
]⟩

private def group60_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902112653839, group60_pathWords62, 3, [5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group60_pathWords62.checked 17902112653839 = true from checked_of_cells (cells := group60_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group60_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3180, some w1370, some w132, some w148, none, some w11, none, none,
  some w6534, some w2, some w15530, some w30574, some w131, some w745, none, some w7022, none, none, none, none,
  some w13297, some w15550, none, some w31268, none, some w0, none, none, none, none, some w7, none,
  none, some w311, none, some w135, none, none, none, none, none, some w4, none, some w31265,
  some w196, some w15773, none, none, none, none, none, none, some w5, some w3564, some w5909, some w789,
  none, none, none, none, none, none, none, some w6, none, some w1679, none, none,
  none, none, none, none, none, none, some w5358, some w15741, none, none, none, none,
  none, none, none, none, none, some w5369, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w23, some w1200, some w1390, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w15257, some w5861,
  none, none, none, none, none, none, none, none, none, some w4012, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2658, some w612, some w25069, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24530, some w25067, none, none, none, none, none, none, none, none,
  none, some w25068
]
private def group60_pathWords63 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371384818225, 434902833265, 508224447265, 581519448625, 0,
  728121033265, 0, 0, 251662788370, 298089816850, 371266852930, 435007077010, 508224447250, 591146739010,
  0, 728069730610, 0, 0, 0, 0, 371265407395, 435007072675, 0,
  568385939875, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 567634237285, 662249441125, 728066365285, 0, 0, 0, 0,
  0, 0, 517982987350, 580150436950, 662265365590, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700391638375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265357640, 726438208840, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700641072265,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946650198, 40920884310, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 39243441480, 43790067016,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43779511337, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2266178646, 2586911830, 2736227414, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2451006792,
  2736219464, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736227369
]⟩

private def group60_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902112653847, group60_pathWords63, 2, [5, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group60_pathWords63.checked 17902112653847 = true from checked_of_cells (cells := group60_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch12 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group60_seed0, group60_seed1, group60_seed2, group60_seed3, group60_seed4, group60_seed5, group60_seed6, group60_seed7, group60_seed8, group60_seed9, group60_seed10, group60_seed11, group60_seed12, group60_seed13, group60_seed14, group60_seed15, group60_seed16, group60_seed17, group60_seed18, group60_seed19, group60_seed20, group60_seed21, group60_seed22, group60_seed23, group60_seed24, group60_seed25, group60_seed26, group60_seed27, group60_seed28, group60_seed29, group60_seed30, group60_seed31, group60_seed32, group60_seed33, group60_seed34, group60_seed35, group60_seed36, group60_seed37, group60_seed38, group60_seed39, group60_seed40, group60_seed41, group60_seed42, group60_seed43, group60_seed44, group60_seed45, group60_seed46, group60_seed47, group60_seed48, group60_seed49, group60_seed50, group60_seed51, group60_seed52, group60_seed53, group60_seed54, group60_seed55, group60_seed56, group60_seed57, group60_seed58, group60_seed59, group60_seed60, group60_seed61, group60_seed62, group60_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group61_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w1489, some w3300, some w3, some w6537, some w11666, some w132, some w15617, none, some w4440, none, none,
  some w26, some w2, some w4399, some w636, some w131, some w549, none, some w50, none, none, none, none,
  some w2687, some w458, none, some w279, none, some w3330, none, none, none, none, some w27, none,
  none, some w97, none, some w135, none, none, none, none, none, some w31, none, some w31263,
  some w650, some w6231, none, none, none, none, none, none, some w34, some w4028, some w1513, some w506,
  none, none, none, none, none, none, none, some w39, none, some w1679, none, none,
  none, none, none, none, none, none, some w1494, some w411, none, none, none, none,
  none, none, none, none, none, some w1562, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w90, some w774, some w943, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2395, some w1794,
  none, none, none, none, none, none, none, none, none, some w5859, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1866, some w1165, some w1738, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w11140, some w7816, none, none, none, none, none, none, none, none,
  none, some w25057
]
private def group61_pathWords0 : PathTable 10 := ⟨#[
  0, 169202981425, 251662788385, 298089816865, 371283630145, 435007167025, 508224447265, 568386034225, 0,
  728069730865, 0, 0, 251665994770, 298089816850, 371384728210, 434886056050, 508224447250, 591146538610,
  0, 728121033010, 0, 0, 0, 0, 371384723875, 434884807075, 0,
  581519354275, 0, 728069730835, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 567265535845, 662265169765, 728065320805, 0, 0, 0, 0,
  0, 0, 517983048790, 580519138390, 662249636950, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700391638375, 0, 0,
  0, 0, 0, 0, 0, 0, 662249629000, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700389414025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391973704, 43774338376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776304937, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2267223126, 2586973270, 2837648470, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2450806392,
  2737268040, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736031529
]⟩

private def group61_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902112686607, group61_pathWords0, 2, [5, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group61_pathWords0.checked 17902112686607 = true from checked_of_cells (cells := group61_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w2306, some w19468, some w132, some w107, none, some w1516, none, none,
  none, some w2, none, none, some w131, none, none, some w1515, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, none, none,
  some w196, some w1937, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w1679, none, none,
  none, none, none, none, none, none, some w8, some w19917, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w25869, some w25993, some w2117, some w14, some w245, some w3660, some w4357,
  some w2023, some w41, none, none, some w17, some w51, some w15, some w258, some w708, some w246, some w2298, some w5876,
  none, none, none, some w134, some w4990, none, some w1742, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w2294, none, some w2083, none, none, none, none,
  none, some w87, some w21, some w27568, some w3408, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, some w4823, none, none, none, none, none, none, none, none, some w28261, some w19212,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w8409, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group61_pathWords1 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371307676705, 435007236385, 508224447265, 591152960545, 0,
  728069731105, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 728069731090, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 728066242405, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700391638375, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726406751560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11144619825, 14870153505, 18630289697, 23211909921, 27188110113, 31764025905, 36813760305,
  40874963745, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27188110098, 31764027954,
  36947060034, 40874963730, 45504358194, 0, 0, 0, 18630611475, 23211551139, 0,
  31764025875, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36810487380, 0, 45400421972, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 35477141349, 40871475045, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43798512999, 0,
  0, 0, 0, 0, 0, 0, 0, 39211984200, 45402776904,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2220258081, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group61_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902112752151, group61_pathWords1, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group61_pathWords1.checked 17902112752151 = true from checked_of_cells (cells := group61_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w1301, some w84, some w132, none, none, some w464, none, none,
  some w26, some w2, some w1300, some w83, some w131, some w453, none, some w50, none, none, none, none,
  some w2687, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, none, none, some w135, none, none, none, none, none, some w31, none, some w694,
  some w650, some w11760, none, none, none, none, none, none, some w34, none, none, some w1254,
  none, none, none, none, none, none, none, some w39, none, some w1679, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w202, some w245, some w3660, none,
  none, none, none, none, some w950, some w51, some w203, some w258, some w708, none, some w124, some w88,
  none, none, none, some w134, some w11298, some w1311, some w1742, none, some w123, some w93, none, none,
  none, none, some w787, some w82, none, none, none, some w474, none, none, none, none,
  none, some w992, some w86, some w7369, some w1948, some w2217, none, none, none, none, none, none,
  some w1022, some w90, some w1873, some w2082, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w24533, some w9160, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w3517
]
private def group61_pathWords2 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 371322364705, 434991899425, 508224447265, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 371322364690, 434991899410, 508224447250, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 371384723875, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 662265169765, 700391638885, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700391638375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 22675039009, 27188110113, 31764025905, 0,
  0, 0, 0, 0, 13226113170, 18630613554, 22675038994, 27188110098, 31764027954,
  0, 40926265650, 45507564562, 0, 0, 0, 18630611475, 23207645715, 27186991635,
  31764025875, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36812441445, 41391572837, 43774478149, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 41391573110, 43798525014, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2452703077, 2737407813, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736867209
]⟩

private def group61_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902112883215, group61_pathWords2, 3, [4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group61_pathWords2.checked 17902112883215 = true from checked_of_cells (cells := group61_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1301, some w84, some w132, some w148, none, some w11, none, none,
  none, some w2, some w1300, some w83, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, none, some w127,
  some w196, some w11760, none, none, none, none, none, none, some w5, none, none, some w1254,
  none, none, none, none, none, none, none, some w6, none, some w1679, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w202, some w245, some w3660, none,
  some w79, some w41, none, none, some w17, some w51, some w203, some w258, some w708, none, none, none,
  none, none, none, some w134, some w11298, some w1311, some w1742, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, none, some w474, none, none, none, none,
  none, some w87, some w21, some w1066, some w896, some w2217, none, none, none, none, none, none,
  some w96, some w23, some w882, some w2082, none, none, none, none, none, none, none, some w115,
  some w35, some w4823, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w8436, some w9160, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1842
]
private def group61_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371322364705, 434991899425, 508224447265, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 371322364690, 434991899410, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 662249441125, 700391638885, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700391638375, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 22675039009, 27188110113, 31764025905, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27188110098, 31764027954,
  0, 0, 0, 0, 0, 0, 18630611475, 23207645715, 27186991635,
  31764025875, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 41390589797, 43774478149, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590070, 43798525014, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43798512999, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2586986341, 2737407813, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735884169
]⟩

private def group61_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902112883223, group61_pathWords3, 3, [4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group61_pathWords3.checked 17902112883223 = true from checked_of_cells (cells := group61_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3180, some w1591, some w132, some w148, none, some w11, none, none,
  none, some w2, none, some w1590, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, some w135, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, some w185, some w1986, some w32475,
  none, none, none, none, none, none, none, some w6, none, some w1679, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w245, some w2750, some w4590,
  some w79, some w41, none, none, some w17, some w273, some w15, some w258, some w3158, none, none, none,
  none, none, none, some w134, some w4990, some w26831, some w1742, some w324, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, none, some w474, none, none, none, none,
  none, some w87, some w21, none, some w1484, some w734, none, none, none, none, none, none,
  some w96, some w23, some w6156, some w3412, none, none, none, none, none, none, none, some w286,
  some w35, some w29145, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, none, none, some w1671, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17793
]
private def group61_pathWords4 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371384818225, 443799937825, 508224447265, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 443799937810, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249441110, 700391638390, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700391638375, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27188110113, 31483077409, 36327037489,
  40926265905, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27188110098, 31483077394,
  0, 0, 0, 0, 0, 0, 18630611475, 23211551139, 27737494035,
  31764025875, 36344965539, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391785814, 43774477398, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 43774477399, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  0, 0, 2844218401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2737407062
]⟩

private def group61_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902113145367, group61_pathWords4, 3, [0, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group61_pathWords4.checked 17902113145367 = true from checked_of_cells (cells := group61_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w132, none, none, some w464, none, none,
  some w26, some w2, some w4399, none, some w131, some w453, none, some w50, none, none, none, some w1490,
  some w2687, none, some w11687, some w279, none, some w56, none, none, none, none, some w27, none,
  none, none, some w598, some w2368, none, none, none, none, none, some w31, none, none,
  some w650, some w4866, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w5359, some w3095, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, some w245, some w3660, none,
  none, none, none, none, some w950, some w51, some w15, some w258, some w708, none, some w124, some w88,
  none, none, none, some w134, some w3058, some w5535, some w1742, none, some w123, some w93, none, none,
  none, none, some w787, some w82, none, none, some w3997, some w1009, none, none, none, none,
  none, some w992, some w86, none, some w1057, some w5047, none, none, none, none, none, none,
  some w1022, some w90, some w5283, some w5291, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6389, none, none, none, none, some w7284,
  none, none, none, none, none, none, none, none, none, some w17791
]
private def group61_pathWords5 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 508224447265, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 371384728210, 0, 508224447250, 581519358610,
  0, 728121033010, 0, 0, 0, 298089261475, 371384723875, 0, 508223891875,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662265427540, 726438278740, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 726438020965, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265415015, 700776007015, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 27188110113, 31764025905, 0,
  0, 0, 0, 0, 13226113170, 18630613554, 23211909906, 27188110098, 31764027954,
  0, 40926265650, 45507564562, 0, 0, 0, 18630611475, 23211354531, 27787340195,
  31764025875, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 0, 0, 39243511380, 43790136916, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 0, 41391589221, 45402392421, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 41391588438, 43798500438, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742292, 0, 0, 0, 0, 2736289364, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2737406277
]⟩

private def group61_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902114718223, group61_pathWords5, 3, [3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group61_pathWords5.checked 17902114718223 = true from checked_of_cells (cells := group61_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3180, none, some w132, some w148, some w1561, some w11, none, none,
  none, some w2, none, none, some w131, none, some w1396, none, none, none, none, some w1490,
  none, none, some w11687, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w598, some w2368, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w5359, some w1610, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w3007, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w14, some w245, some w3660, none,
  some w79, some w41, none, none, some w17, some w51, some w15, some w258, some w708, none, none, some w2026,
  none, none, none, some w134, some w3058, some w18276, some w1742, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, some w3997, some w1009, none, none, none, none,
  none, some w87, some w21, none, some w1057, some w5047, none, none, none, none, none, none,
  some w96, some w23, some w5283, some w2219, none, none, none, none, none, none, none, some w115,
  some w35, some w2398, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  some w1702, none, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w7775, none, none, none, some w9141, none,
  none, none, none, none, none, none, none, none, some w14710
]
private def group61_pathWords6 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371384818225, 0, 508224447265, 581519448625, 662268372865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  662255920450, 0, 0, 0, 0, 298089261475, 0, 0, 508223891875,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662265427540, 726438278740, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662265415015, 728017028455, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700490077225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23211909921, 27188110113, 31764025905, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27188110098, 31764027954,
  0, 0, 43780629826, 0, 0, 0, 18630611475, 23211354531, 27187554723,
  31764025875, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 39243511380, 43790136916, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41391589221, 45402392421, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391588438, 45501064278, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45501007207, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 1418306337, 0, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450709796, 0, 0, 0, 2451076692, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2586974277
]⟩

private def group61_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902114718231, group61_pathWords6, 3, [0, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group61_pathWords6.checked 17902114718231 = true from checked_of_cells (cells := group61_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w65, some w3299, some w3, none, none, some w132, none, some w443, some w464, none, none,
  some w26, some w2, some w4399, none, some w131, some w453, some w527, some w50, none, none, none, none,
  some w2687, none, some w417, some w279, none, some w3328, none, none, none, none, some w27, none,
  none, none, some w62, some w135, none, none, none, none, none, some w31, none, none,
  some w650, some w4866, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1163, some w604, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w3572, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, some w245, some w3660, none,
  none, some w1204, none, none, some w950, some w51, some w15, some w258, some w708, none, some w124, some w88,
  none, none, none, some w134, none, some w5535, some w1742, none, some w3998, some w93, none, none,
  none, none, some w787, some w82, none, none, some w584, some w326, none, none, none, none,
  none, some w992, some w86, none, some w282, some w1542, none, none, none, none, none, none,
  some w1022, some w90, some w1623, some w1055, none, none, none, none, none, none, none, some w904,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w24096, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2112
]
private def group61_pathWords7 : PathTable 10 := ⟨#[
  0, 153168078145, 251566449985, 298089816865, 0, 0, 508224447265, 0, 662272697665,
  700776408385, 0, 0, 251665994770, 298089816850, 371384728210, 0, 508224447250, 581519358610,
  662251595650, 728121033010, 0, 0, 0, 0, 371384723875, 0, 508216641955,
  581519354275, 0, 726528316435, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 726438020965, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662249686375, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420880425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 27188110113, 31764025905, 0,
  0, 43797407041, 0, 0, 13226113170, 18630613554, 23211909906, 27188110098, 31764027954,
  0, 40926265650, 45507564562, 0, 0, 0, 18630611475, 0, 27787340195,
  31764025875, 0, 39333549075, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 0, 41390606181, 43789879141, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 41390605398, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2017540754, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552317287
]⟩

private def group61_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902116815375, group61_pathWords7, 3, [1, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group61_pathWords7.checked 17902116815375 = true from checked_of_cells (cells := group61_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w19496, none, some w1472, none, some w13, none, none,
  some w26, some w2, some w824, some w6195, some w9436, some w453, none, some w12, none, none, none, none,
  none, some w4194, none, some w279, none, some w56, none, none, none, none, some w27, none,
  some w699, none, none, some w135, none, none, none, none, none, some w31, none, none,
  none, some w3008, none, none, none, none, none, none, some w34, none, some w813, some w5097,
  none, none, none, none, none, none, none, some w39, none, some w32568, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w2072, some w291, some w14, none, some w275, none,
  some w80, some w449, none, none, some w950, some w51, some w15, some w10145, some w289, some w2977, some w85, some w88,
  none, none, none, some w134, some w6898, none, some w27217, none, some w123, some w93, none, none,
  none, none, some w787, some w986, some w7884, none, none, some w474, none, none, none, none,
  none, some w992, some w86, none, none, some w588, none, none, none, none, none, none,
  some w1022, some w90, some w8565, some w29290, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w6399, some w1021, none, some w3519, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4118, none, some w936, none, none, none, none, none, none,
  none, none, none, some w8447
]
private def group61_pathWords8 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444617435425, 0, 581519517985, 0,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 444617276050, 508292641810, 581519358610,
  0, 728121033490, 0, 0, 0, 0, 0, 444617271715, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 701172909925, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 726438008950, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 701172909415, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 14049315105, 18630611505, 23211909921, 0, 31768290081, 0,
  40926266145, 45507564593, 0, 0, 13226113170, 18630613554, 23211909906, 27256304658, 31768290066,
  36344969874, 40926266130, 45507564562, 0, 0, 0, 18630611475, 23211876675, 0,
  31768256835, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27256304148, 31768257300, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 39243241590, 43823306838, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2023371794, 2271560466, 0, 2844082962, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2300659047, 0, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837648472
]⟩

private def group61_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902129398319, group61_pathWords8, 3, [1, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group61_pathWords8.checked 17902129398319 = true from checked_of_cells (cells := group61_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w19496, some w440, some w1472, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w32773,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1804, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w2072, some w291, some w14, some w3270, some w275, none,
  some w80, some w41, none, none, some w17, some w51, some w15, some w26869, some w289, some w2977, some w85, some w204,
  none, none, none, some w134, none, some w2596, none, some w324, some w16, some w92, none, none,
  none, none, some w73, some w406, some w956, none, none, some w474, none, none, none, none,
  none, some w87, some w21, none, none, some w588, none, none, none, none, none, none,
  some w96, some w23, some w1710, some w1069, none, none, none, none, none, none, none, some w115,
  some w35, some w2549, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, some w2958, none, some w1008,
  none, none, none, none, none, some w1538, none, none, none, some w2064, none, none,
  none, none, none, some w3519, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w11184
]
private def group61_pathWords9 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444617435425, 508292641825, 581519517985, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726406551670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726406551160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 14049315105, 18630611505, 23211909921, 27256304673, 31768290081, 0,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27788589714, 31768290066,
  36344969874, 40926266130, 45507564594, 0, 0, 0, 18630611475, 0, 27788585379,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391773814, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45400409447, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609786417, 0, 1166648097, 0, 0, 0,
  0, 0, 2844082977, 0, 0, 0, 1166648082, 0, 0,
  0, 0, 0, 2844082962, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2735904852
]⟩

private def group61_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902129398327, group61_pathWords9, 3, [0, 1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group61_pathWords9.checked 17902129398327 = true from checked_of_cells (cells := group61_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, some w6195, none, some w453, none, some w50, none, none, none, none,
  none, some w4194, none, some w279, none, some w56, none, none, none, none, some w27, some w344,
  some w699, none, none, some w4209, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, some w5097,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w691, some w291, some w14, none, some w275, none,
  none, some w6518, none, none, some w436, some w51, some w15, some w15034, some w289, some w2753, some w124, some w88,
  none, none, none, some w134, none, some w26860, some w1166, some w2499, some w123, some w93, none, none,
  none, none, some w787, some w986, some w7884, none, none, some w474, none, none, none, none,
  none, some w400, some w86, none, none, some w588, none, none, none, none, none, none,
  some w479, some w90, some w4371, some w13215, none, none, none, none, none, none, none, some w662,
  some w113, some w838, none, none, none, none, none, none, none, none, some w711, some w2506,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3644, none, none, none,
  none, some w894, none, some w1641, none, none, none, none, none, none, none, some w1295,
  none, some w2166, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w8447
]
private def group61_pathWords10 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 444617276050, 0, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 0, 444617271715, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  508292641300, 0, 0, 700776408340, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 726438008950, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 13581641025, 18630611505, 23211909921, 0, 31768290081, 0,
  0, 43798525521, 0, 0, 15729124626, 18630613554, 23211909906, 27788393106, 31768290066,
  36344773266, 40926265650, 45507564562, 0, 0, 0, 18630611475, 0, 27788388771,
  31763540387, 36344768931, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27256304148, 31768257300, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 41391577206, 45402380406, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 45402379896,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983061522, 0, 0, 0,
  0, 2271559986, 0, 2844222738, 0, 0, 0, 0, 0,
  0, 0, 2271559971, 0, 2844222739, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837648472
]⟩

private def group61_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902129398351, group61_pathWords10, 3, [1, 2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group61_pathWords10.checked 17902129398351 = true from checked_of_cells (cells := group61_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1855, none, some w148, none, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w19494,
  some w112, some w3433, none, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w3444,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w971, none, some w291, some w14, none, some w275, none,
  some w79, some w41, none, none, some w436, some w51, some w15, some w15034, some w289, some w2753, none, some w1132,
  none, none, none, some w134, none, some w3528, none, some w2499, some w16, some w1251, none, none,
  none, none, some w73, some w406, some w956, none, some w1225, some w1131, none, none, none, none,
  none, some w400, some w21, none, none, some w588, none, none, none, none, none, none,
  some w479, some w23, some w4371, some w13215, none, none, none, none, none, none, none, some w662,
  some w35, some w4821, none, none, none, none, none, none, none, none, some w711, some w2506,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w11091, none, none, none, some w12728,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12648
]
private def group61_pathWords11 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444617366065, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444614289700,
  508292641060, 581516372260, 0, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 700436355190, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 0, 18630611505, 23211909921, 0, 31768290081, 0,
  40926265905, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 27788393106, 31768290066,
  36344773266, 0, 45507563826, 0, 0, 0, 18630611475, 0, 27792655635,
  0, 36344768931, 40926265875, 45507563811, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 0, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 41391577206, 45402380406, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41390589287, 43774477671, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 45402379896,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1736774436, 0, 0, 0, 2844070692, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2735904854
]⟩

private def group61_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902129398359, group61_pathWords11, 3, [3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group61_pathWords11.checked 17902129398359 = true from checked_of_cells (cells := group61_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, none, some w464, none, none,
  some w26, some w2, none, some w600, none, some w453, none, some w50, none, none, none, some w476,
  none, some w4194, none, some w279, none, some w56, none, none, none, none, some w27, some w30710,
  some w699, some w3434, none, some w580, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, some w5097,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w291, some w14, some w15035, some w275, some w2754,
  none, some w1037, none, none, some w950, some w51, some w15, none, some w289, none, some w124, some w88,
  none, none, none, some w134, none, some w3976, some w1166, none, some w123, some w176, none, none,
  none, none, some w787, some w986, some w7884, none, some w1116, some w920, none, none, none, none,
  none, some w146, some w86, none, none, some w588, none, none, none, none, none, none,
  some w159, some w90, some w2151, some w2081, none, none, none, none, none, none, none, some w200,
  some w113, some w838, none, none, none, none, none, none, none, none, some w234, some w114,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9113, none, none, none, some w9187,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1738
]
private def group61_pathWords12 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 444690797650, 0, 581519358610,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 444617271715, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444615729940,
  508292641300, 581517812500, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 726438008950, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611505, 23211909921, 27788483121, 31768290081, 36344863281,
  0, 45507564081, 0, 0, 13226113170, 18630613554, 23211909906, 0, 31768290066,
  0, 40926265650, 45507564562, 0, 0, 0, 18630611475, 0, 27792659475,
  31763540387, 0, 40926265635, 45507564051, 0, 0, 0, 0, 23211877140,
  27256304148, 31768257300, 0, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 41390594166, 43789867126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1736778516, 0, 0, 0, 2844074772, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2837648470
]⟩

private def group61_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902129398415, group61_pathWords12, 3, [3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group61_pathWords12.checked 17902129398415 = true from checked_of_cells (cells := group61_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, some w477, none, some w453, none, some w50, none, none, none, none,
  none, some w4194, none, some w279, none, some w56, none, none, none, none, some w27, some w15562,
  some w699, some w2183, none, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, some w5097,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, some w10153, some w275, some w1421,
  none, some w141, none, none, some w950, some w51, some w15, none, some w289, none, some w124, some w142,
  none, none, none, some w134, none, some w3152, some w1166, none, some w123, some w93, none, none,
  none, none, some w787, some w986, some w3060, none, some w684, some w1276, none, none, none, none,
  none, some w992, some w86, none, none, some w588, none, none, none, none, none, none,
  some w1022, some w90, some w8565, some w10341, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w1485,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14553, none, none, none, some w12730,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1738
]
private def group61_pathWords13 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 444690813970, 0, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 0, 444617271715, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444616839700,
  508292641300, 581518922260, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 726438008950, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 27788552481, 31768290081, 36344932641,
  0, 45507564321, 0, 0, 13226113170, 18630613554, 23211909906, 0, 31768290066,
  0, 40926265650, 45507564306, 0, 0, 0, 18630611475, 0, 27792643155,
  31763540387, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27256304148, 31763108372, 0, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 39243241590, 45400414326, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1736782356, 0, 0, 0, 2844078612, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2837648470
]⟩

private def group61_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902129398543, group61_pathWords13, 3, [3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group61_pathWords13.checked 17902129398543 = true from checked_of_cells (cells := group61_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, some w730, some w6195, some w9435, some w453, none, some w50, none, none, none, some w19363,
  none, some w4194, none, some w279, none, some w56, none, none, none, none, some w27, none,
  some w699, none, some w8073, some w135, none, none, none, none, none, some w31, none, none,
  none, some w2775, none, none, none, none, none, none, some w34, none, some w813, some w5097,
  none, none, none, none, none, none, none, some w39, none, some w32558, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, none, some w275, none,
  none, none, none, none, some w950, some w10113, some w15, some w8482, some w289, none, some w124, some w88,
  none, none, none, some w134, some w2666, none, some w27152, none, some w123, some w93, none, none,
  none, none, some w787, some w986, some w7884, some w1109, some w18795, some w29280, none, none, none, none,
  none, some w992, some w86, none, some w11517, some w588, none, none, none, none, none, none,
  some w1022, some w90, some w8565, some w29278, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3052,
  some w9120, none, none, some w3816, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w11113, none, none, some w1738, none, none, none, none,
  none, none, none, none, none, some w25713
]
private def group61_pathWords14 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 361154255410, 444617276050, 507147491890, 581519358610,
  0, 728121033010, 0, 0, 0, 298624035235, 0, 444617271715, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 662265296980, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700776407365, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 726438008950, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700776268135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 0, 31768290081, 0,
  0, 0, 0, 0, 13226113170, 17554774578, 23211909906, 26111154738, 31768290066,
  0, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22572140835, 0,
  31696718115, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27256304148, 31768257300, 36946712148, 39243380820, 43798517268, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 0, 41391581061, 43774478181, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 39243241590, 43798516758, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1703518994,
  1985518130, 0, 0, 2844082482, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371286, 0, 0, 2837648470, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2844082535
]⟩

private def group61_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902129399311, group61_pathWords14, 3, [1, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group61_pathWords14.checked 17902129399311 = true from checked_of_cells (cells := group61_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, some w1855, some w1558, some w148, some w13427, some w11, none, none,
  none, some w2, none, none, some w1117, none, some w13424, none, none, none, none, some w19363,
  some w1252, none, some w13336, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, some w8073, some w135, none, none, none, none, none, some w4, none, some w4410,
  none, some w1177, none, none, none, none, none, none, some w31037, none, some w129, none,
  none, none, none, none, none, none, none, some w31280, none, some w13492, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w32498, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w14, none, some w275, some w2123,
  some w79, some w41, none, none, some w17, some w51, some w15, some w18249, some w289, some w1693, none, some w19080,
  none, none, none, some w134, some w6893, some w2596, some w7352, some w324, some w16, some w92, none, none,
  none, none, some w73, some w406, some w956, some w27590, some w18795, some w15490, none, none, none, none,
  none, some w87, some w21, none, some w1709, some w1676, none, none, none, none, none, none,
  some w96, some w27582, some w1710, some w19294, none, none, none, none, none, none, none, some w115,
  some w15287, some w15487, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w24688, some w17943,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17773
]
private def group61_pathWords15 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 444617366065, 517983061345, 581519448625, 662268381025,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  662253831490, 0, 0, 0, 0, 298624035235, 361337686435, 0, 507112688035,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 662265296980, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 581451813445, 0, 728120767045, 0, 0, 0, 0,
  0, 0, 516808090390, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 572348051815, 0, 728085180775, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700456653865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23211909921, 0, 31768290081, 36946724193,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 26099680578, 31768290066,
  36946666818, 0, 43778540866, 0, 0, 0, 18630611475, 22592124435, 27788585379,
  32365630995, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 35803867428, 39243380820, 45505450788, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 40925999685, 45507547717, 0, 0, 0,
  0, 0, 0, 32373941334, 35771753238, 41391773814, 45505323798, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40890413415, 45505323367, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2555777828, 2844090660, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736149545
]⟩

private def group61_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902129399319, group61_pathWords15, 3, [3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group61_pathWords15.checked 17902129399319 = true from checked_of_cells (cells := group61_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w65, some w30168, some w3, none, none, some w634, none, some w6573, some w464, none, none,
  some w26, some w2, some w698, some w6195, some w793, some w453, some w7007, some w50, none, none, none, none,
  some w609, some w4194, some w6989, some w279, none, some w32800, none, none, none, none, some w27, none,
  some w699, none, some w757, some w135, none, none, none, none, none, some w31, none, some w5074,
  none, some w800, none, none, none, none, none, none, some w31033, none, some w813, some w5097,
  none, none, none, none, none, none, none, some w31278, none, some w6599, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w32482, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1273, some w124, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w894, some w398, some w3816, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w12628, some w8447, none, none, none, none, none, none, none, none,
  none, some w12651
]
private def group61_pathWords16 : PathTable 10 := ⟨#[
  0, 153168078145, 251564361025, 298089816865, 0, 0, 517983069505, 0, 662270608705,
  700776408385, 0, 0, 251665994770, 298089816850, 361107130210, 444617276050, 517982995810, 581519358610,
  662251603810, 728121033010, 0, 0, 0, 0, 361086028195, 444617271715, 507364346275,
  581519354275, 0, 726494893075, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 662249568340, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 581474857285, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 516806650150, 0, 662265157750, 726438008950, 0, 0, 0,
  0, 0, 0, 0, 572325007975, 0, 728085115495, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700421010985,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  36946658658, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2271559986, 2557891602, 2844082482, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586973272,
  2837648472, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736018985
]⟩

private def group61_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902129400335, group61_pathWords16, 2, [1, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group61_pathWords16.checked 17902129400335 = true from checked_of_cells (cells := group61_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, some w6195, some w422, some w453, some w6574, some w50, none, none, none, none,
  none, some w4194, none, some w279, none, some w56, none, none, none, none, some w27, none,
  some w699, none, none, some w135, none, none, none, none, none, some w31, none, some w2310,
  none, some w374, none, none, none, none, none, none, some w31032, none, some w813, some w5097,
  none, none, none, none, none, none, none, some w31277, none, some w11781, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w32592, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, none, some w275, none,
  some w28283, none, none, none, some w950, some w51, some w15, some w7318, some w289, some w607, some w124, some w88,
  none, none, none, some w134, some w2882, none, some w2889, none, some w123, some w93, none, none,
  none, none, some w787, some w986, some w7884, some w27593, some w11462, some w7432, none, none, none, none,
  none, some w992, some w86, none, some w564, some w1274, none, none, none, none, none, none,
  some w1022, some w27578, some w8565, some w13254, none, none, none, none, none, none, none, some w904,
  some w13096, some w9408, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12473, none, none,
  none, none, none, some w8460, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w25718
]
private def group61_pathWords17 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 444617276050, 517983327250, 581519358610,
  662338819090, 728121033010, 0, 0, 0, 0, 0, 444617271715, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 581492613445, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 516806580790, 0, 662265157750, 726438008950, 0, 0, 0,
  0, 0, 0, 0, 572323898215, 0, 728085111655, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701816455465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 0, 31768290081, 0,
  39248692545, 0, 0, 0, 13226113170, 18630613554, 23211909906, 26752865298, 31768290066,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22568077155, 0,
  32365430115, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27256304148, 31768257300, 35806417428, 39211923540, 45505458708, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 0, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32365548630, 35770243638, 39243241590, 45505319478, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 40890344295, 45505319783, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1166500626, 0, 0,
  0, 0, 0, 2844091154, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844091156
]⟩

private def group61_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902129402383, group61_pathWords17, 3, [1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group61_pathWords17.checked 17902129402383 = true from checked_of_cells (cells := group61_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1855, some w59, some w148, some w695, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, some w135, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, none, some w309, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w14, some w2806, some w275, some w188,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w289, none, some w3680, none,
  none, none, none, some w134, none, some w2596, none, some w324, some w16, some w92, none, none,
  none, none, some w73, some w406, some w956, none, some w11462, some w2550, none, none, none, none,
  none, some w87, some w21, some w1872, some w160, some w475, none, none, none, none, none, none,
  some w10181, some w23, some w1710, some w2303, none, none, none, none, none, none, none, some w10201,
  some w2393, some w4183, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w9387, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2735,
  none, none, some w12540, none, none, some w2962, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w6053, none, none, some w5793,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group61_pathWords18 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444617366065, 517983327265, 581519448625, 662338819105,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728085173095, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23211909921, 26752865313, 31768290081, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 31768290066,
  0, 41396176194, 0, 0, 0, 0, 18630611475, 0, 27788585379,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 0, 39211923540, 45505458468, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36343288389, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32300505654, 36946650198, 41391773814, 45505323318, 0, 0,
  0, 0, 0, 0, 0, 35771753319, 40890405735, 45505323879, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43863528489, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166500641, 0, 0, 1985516081,
  0, 0, 2844091169, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2018914596, 0, 0, 2844091172, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group61_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902129402391, group61_pathWords18, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group61_pathWords18.checked 17902129402391 = true from checked_of_cells (cells := group61_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, some w13328, none, some w453, none, some w50, none, none, none, none,
  none, some w4194, none, some w279, none, some w56, none, none, none, none, some w27, some w13325,
  some w699, some w311, none, some w32559, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, some w2618,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w12749, some w691, some w291, some w14, none, some w275, none,
  none, some w29281, none, none, some w10111, some w51, some w15, some w18293, some w289, some w18561, some w124, some w88,
  none, none, none, some w134, none, some w26794, some w1166, some w27594, some w123, some w93, none, none,
  none, none, some w787, some w986, some w7884, some w2980, some w928, some w4014, none, none, none, none,
  none, some w992, some w86, some w958, none, some w5583, none, none, none, none, none, none,
  some w1022, some w90, some w13128, some w29721, none, none, none, none, none, none, none, some w904,
  some w113, some w29279, none, none, none, none, none, none, none, none, some w10291, some w19210,
  none, none, none, none, none, none, none, none, none, some w9381, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2064, none, none,
  none, some w894, none, some w25720, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12576, none, some w17945,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w8447
]
private def group61_pathWords19 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 442722982450, 0, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 0, 444617271715, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 442687461460,
  508292641300, 591147398740, 0, 700776277780, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 700776387670, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9572996721, 13581641025, 18630611505, 23211909921, 0, 31768290081, 0,
  0, 43798517361, 0, 0, 15728994066, 18630613554, 23211909906, 27253619346, 31768290066,
  35809999506, 40926265650, 45507564562, 0, 0, 0, 18630611475, 0, 27670186275,
  31763540387, 35809995171, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27256304148, 31768257300, 36812453460, 41391584852, 45402388052, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36946712421, 0, 43798524229, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 41391585366, 45402388566, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 43798516759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391584856, 45402388056,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43790067081, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1166648082, 0, 0,
  0, 2271559986, 0, 2844092178, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2300671572, 0, 2844092180, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837648472
]⟩

private def group61_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902129431055, group61_pathWords19, 3, [1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group61_pathWords19.checked 17902129431055 = true from checked_of_cells (cells := group61_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1855, none, some w148, none, some w11, none, none,
  none, some w2, none, some w13327, none, some w745, none, none, none, none, none, some w19358,
  none, some w15557, none, none, none, some w0, none, none, none, none, some w7, some w30612,
  some w112, some w31281, none, some w13493, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w3564, some w129, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w3732, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w12749, some w5234, some w291, some w14, none, some w275, none,
  some w79, some w41, none, none, some w10111, some w51, some w15, some w18293, some w289, some w18561, some w1694, some w19297,
  none, none, none, some w134, some w1741, some w5532, some w27039, some w4594, some w16, some w4827, none, none,
  none, none, some w73, some w406, some w956, some w2980, some w15288, some w13255, none, none, none, none,
  none, some w87, some w21, some w5263, none, some w1241, none, none, none, none, none, none,
  some w96, some w23, some w1200, some w1390, none, none, none, none, none, none, none, some w27583,
  some w35, some w19295, none, none, none, none, none, none, none, none, some w10291, some w19210,
  none, none, none, none, none, none, none, none, none, some w4012, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12516, none, none, none, some w2740,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12658
]
private def group61_pathWords20 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444617366065, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 442711508290, 0, 591146739010,
  0, 0, 0, 0, 0, 283860371875, 0, 442688178595, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 436057909540,
  508292641060, 572959992100, 0, 728087597860, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 580150436950, 662249429110, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700472181400, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9572996721, 15722632817, 18630611505, 23211909921, 0, 31768290081, 0,
  40926265905, 45507564577, 0, 0, 15728994066, 18630613554, 23211909906, 27253619346, 31768290066,
  35809999506, 41390925122, 45505474866, 0, 0, 0, 18630611475, 22583675299, 27181811475,
  30371318179, 36813760275, 40926265875, 45403694867, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 36812453460, 40892830500, 45505474852, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36259402309, 0, 45507228229, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40920884310, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 35771753239, 41390589287, 45505323799, 0,
  0, 0, 0, 0, 0, 0, 0, 41391584856, 45402388056,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43779511337, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703351076, 0, 0, 0, 2844201764, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2736879702
]⟩

private def group61_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902129431063, group61_pathWords20, 3, [3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group61_pathWords20.checked 17902129431063 = true from checked_of_cells (cells := group61_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w5887, none, some w499, none, some w464, none, none,
  some w26, some w2, none, some w636, none, some w549, none, some w50, none, none, none, some w4393,
  none, some w4194, none, some w279, none, some w56, none, none, none, none, some w27, some w30614,
  some w699, some w31283, none, some w5102, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w4028, some w813, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w986, none, some w407, none, some w5299, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w90, none, some w943, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w114,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6392, none, some w14619, none, some w3054,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1866, none, some w1738, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w8447
]
private def group61_pathWords21 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 442979943745, 0, 591147787585, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 434886056050, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 279833840035, 0, 444617271715, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 436059349780,
  508292641300, 572961432340, 0, 728087601940, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 580519138390, 662265157750, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27256304148, 0, 36946736724, 0, 45505475092, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946711638, 0, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703355156, 0, 2238128916, 0, 2844205844, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2267223126, 0, 2837648470, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837648472
]⟩

private def group61_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902129463823, group61_pathWords21, 2, [3, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group61_pathWords21.checked 17902129463823 = true from checked_of_cells (cells := group61_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w383, none, some w387, none, none, none, some w464, none, none,
  some w26, some w382, none, some w386, none, some w453, none, some w50, none, none, none, none,
  none, some w4194, none, some w279, none, some w56, none, none, none, none, some w27, none,
  some w699, none, none, some w135, none, none, none, none, none, some w31, none, some w694,
  none, none, none, none, none, none, none, none, some w34, none, some w5356, some w1254,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w5355, some w32780, none, none, none, none,
  none, none, none, none, none, some w5631, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w12801, some w202, some w18320, some w2254, none,
  none, none, none, none, some w25911, some w3969, some w203, some w4996, some w2253, none, some w124, some w88,
  none, none, none, some w9208, some w7857, some w10148, some w1166, none, some w123, some w93, none, none,
  none, none, some w787, some w986, some w7884, none, none, some w474, none, none, none, none,
  none, some w992, some w86, some w7369, some w1948, some w2217, none, none, none, none, none, none,
  some w1022, some w90, some w28279, some w2082, none, none, none, none, none, none, none, some w904,
  some w113, some w13168, none, none, none, none, none, none, none, none, some w28278, some w7974,
  none, none, none, none, none, none, none, none, none, some w10319, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3644, none, none, some w3052,
  none, none, none, some w3816, none, none, none, none, none, some w9987, none, none,
  none, some w5511, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1738
]
private def group61_pathWords22 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 306646197025, 0, 443548279585, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 306646197010, 0, 443548279570, 0, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 0, 444617271715, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265165910, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265165400, 726438016600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637996425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 19165385265, 22675039009, 27721765425, 31231419169, 0,
  0, 0, 0, 0, 13228202130, 19165387314, 22675038994, 27721767474, 31231419154,
  0, 40926265650, 45507564562, 0, 0, 0, 19165385235, 23207160227, 27721765395,
  31763540387, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27256304148, 31768257300, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36812441445, 41391572837, 43774478149, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 39243249750, 43798525014, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 43774477639, 0,
  0, 0, 0, 0, 0, 0, 0, 39243249240, 43789874776,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776435593, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983061522, 0, 0, 1703518994,
  0, 0, 0, 2844082482, 0, 0, 0, 0, 0,
  1736786211, 0, 0, 0, 2844082467, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2837648470
]⟩

private def group61_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902129660431, group61_pathWords22, 3, [1, 2, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group61_pathWords22.checked 17902129660431 = true from checked_of_cells (cells := group61_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, some w6195, some w1111, some w453, none, some w50, none, none, none, some w1490,
  none, some w4194, none, some w279, none, some w56, none, none, none, none, some w27, none,
  some w699, none, some w598, some w2368, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, some w5097,
  none, none, none, none, none, none, none, some w39, none, some w3095, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, none, some w275, none,
  none, none, none, none, some w950, some w51, some w15, some w1618, some w289, none, some w124, some w88,
  none, none, none, some w134, some w3058, none, some w4780, none, some w123, some w93, none, none,
  none, none, some w787, some w986, some w7884, none, some w3997, some w1009, none, none, none, none,
  none, some w992, some w86, none, some w1057, some w5047, none, none, none, none, none, none,
  some w1022, some w90, some w8565, some w5291, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3052,
  some w9120, none, none, some w3816, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5775, none, none, some w1738, none, none, none, none,
  none, none, none, none, none, some w936
]
private def group61_pathWords23 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 444617276050, 508217039410, 581519358610,
  0, 728121033010, 0, 0, 0, 298089261475, 0, 444617271715, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 662265427540, 726438278740, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 726438008950, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700776007015, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 0, 31768290081, 0,
  0, 0, 0, 0, 13226113170, 18630613554, 23211909906, 27180702258, 31768290066,
  0, 40926265650, 45507564562, 0, 0, 0, 18630611475, 23211354531, 0,
  31763564835, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27256304148, 31768257300, 0, 39243511380, 43790136916, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 0, 41391589221, 45402392421, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 39243241590, 43798500438, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1703518994,
  1985518130, 0, 0, 2844082482, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2022839382, 0, 0, 2837648470, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2736866663
]⟩

private def group61_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902131495439, group61_pathWords23, 3, [1, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group61_pathWords23.checked 17902131495439 = true from checked_of_cells (cells := group61_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1855, some w2555, some w148, some w1561, some w11, none, none,
  none, some w2, none, none, none, none, some w1396, none, none, none, none, some w1490,
  none, none, some w1528, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, some w598, some w2368, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, none, some w1610, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w3007, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w14, some w4570, some w275, none,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w289, none, none, some w2026,
  none, none, none, some w134, some w3058, some w2596, some w4783, some w324, some w16, some w92, none, none,
  none, none, some w73, some w406, some w956, none, some w3997, some w1009, none, none, none, none,
  none, some w87, some w21, none, some w1057, some w5047, none, none, none, none, none, none,
  some w96, some w23, some w1710, some w2219, none, none, none, none, none, none, none, some w115,
  some w35, some w2398, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, none, none, none, some w193, some w3267, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w9141, some w7284,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25070
]
private def group61_pathWords24 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444617366065, 508217764225, 581519448625, 662268372865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  662255920450, 0, 0, 0, 0, 298089261475, 0, 0, 508217624995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 662265427540, 726438278740, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728017028455, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700490077225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23211909921, 27181427073, 31768290081, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 31768290066,
  0, 0, 43780629826, 0, 0, 0, 18630611475, 23211354531, 27788585379,
  31763634195, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 0, 39243511380, 43790136916, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41391589221, 45402392421, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391773814, 45501064278, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45501007207, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 0, 0,
  0, 2557891617, 2844082737, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2451076692, 2736289364, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736280617
]⟩

private def group61_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902131495447, group61_pathWords24, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group61_pathWords24.checked 17902131495447 = true from checked_of_cells (cells := group61_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w65, some w3299, some w3, none, none, none, none, some w443, some w464, none, none,
  some w26, some w2, none, some w6195, some w624, some w453, some w527, some w50, none, none, none, none,
  none, some w4194, some w417, some w279, none, some w3328, none, none, none, none, some w27, none,
  some w699, none, some w62, some w135, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, some w5097,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w3572, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w950, none, none, some w1224, some w289, none, none, some w88,
  none, none, none, none, none, some w755, some w1166, none, none, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1022, none, none, some w1055, none, none, none, none, none, none, none, none,
  none, some w1144, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3644, none, none, some w3052,
  some w9120, none, none, some w3816, none, none, none, none, none, some w9987, some w24039, none,
  none, some w25510, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5775, none, none, some w3135, none, none, none, none,
  none, none, none, none, none, some w936
]
private def group61_pathWords25 : PathTable 10 := ⟨#[
  0, 153168078145, 251566449985, 298089816865, 0, 0, 0, 0, 662272697665,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 444617276050, 508216715650, 581519358610,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 444617271715, 508216641955,
  581519354275, 0, 726528316435, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 662249698900, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 726438008950, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420880425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 13226113170, 0, 0, 27180378498, 31768290066,
  0, 0, 45507564562, 0, 0, 0, 0, 0, 27180304803,
  31763540387, 0, 0, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32365548630, 0, 0, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983061522, 0, 0, 1703518994,
  1985518130, 0, 0, 2844082482, 0, 0, 0, 0, 0,
  1736786211, 1985516051, 0, 0, 2837992467, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2022839382, 0, 0, 2843874390, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2736866663
]⟩

private def group61_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902133592591, group61_pathWords25, 2, [1, 2, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group61_pathWords25.checked 17902133592591 = true from checked_of_cells (cells := group61_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w132, none, none, some w464, none, none,
  some w26, some w2, some w4399, some w6195, some w131, some w453, none, some w50, none, none, none, none,
  some w2687, some w4194, some w30933, some w279, none, some w56, none, none, none, none, some w27, none,
  some w699, none, none, some w135, none, none, none, none, none, some w31, none, none,
  some w650, some w4866, none, none, none, none, none, none, some w34, none, some w813, some w5097,
  none, none, none, none, none, none, none, some w39, some w5908, some w1679, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w258, some w289, none, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1022, none, none, some w3412, none, none, none, none, none, none, none, none,
  none, some w838, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3052,
  some w17427, none, none, some w3816, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5775, none, none, some w1738, none, none, none, none,
  none, none, none, none, none, some w936
]
private def group61_pathWords26 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 508224447265, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 371384728210, 444617276050, 508224447250, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 371384723875, 444617271715, 508286806435,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 726438020965, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 726438008950, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265169255, 700391638375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 27188110098, 31768290066,
  0, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32365548630, 0, 0, 43774477398, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1703518994,
  1985495346, 0, 0, 2844082482, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2022839382, 0, 0, 2837648470, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2736866663
]⟩

private def group61_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902146175503, group61_pathWords26, 2, [1, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group61_pathWords26.checked 17902146175503 = true from checked_of_cells (cells := group61_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3180, some w1855, some w132, some w148, none, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, some w135, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w2617, some w1679, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w14, some w245, some w275, none,
  some w79, some w41, none, none, some w17, some w51, some w15, some w258, some w289, none, none, none,
  none, none, none, some w134, some w4990, some w2596, some w1742, some w324, some w16, some w92, none, none,
  none, none, some w73, some w406, some w956, none, none, some w474, none, none, none, none,
  none, some w87, some w21, none, some w1484, some w734, none, none, none, none, none, none,
  some w96, some w23, some w4608, some w3412, none, none, none, none, none, none, none, some w115,
  some w35, some w4823, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, none, some w6847, none, none, some w3267, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, none, none, some w11184,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group61_pathWords27 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371384818225, 444617366065, 508224447265, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249440615, 700391638375, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23211909921, 27188110113, 31768290081, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27188110098, 31768290066,
  0, 0, 0, 0, 0, 0, 18630611475, 23211551139, 27788585379,
  31764025875, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590038, 43774477398, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43798512999, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 0, 1985251617,
  0, 0, 2844082737, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 0, 0, 2735904852, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group61_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902146175511, group61_pathWords27, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group61_pathWords27.checked 17902146175511 = true from checked_of_cells (cells := group61_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w31050, some w1472, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w32772, none, none,
  none, none, none, none, none, none, some w8, some w1804, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w489, some w342, some w14, some w448, some w5817, some w27622,
  some w80, some w1334, none, none, some w17, some w349, some w15, none, some w27327, some w2977, some w85, some w1358,
  none, none, none, some w134, none, none, some w2673, some w324, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, none, some w474, none, none, none, none,
  none, some w671, some w21, none, none, some w588, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w2549, none, none, none, none, none, none, none, none, some w348, some w29708,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1499, none, none, some w1918, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group61_pathWords28 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 517095008545, 581519517985, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 726406551175, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726406551160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 15729054753, 18631729953, 23211909921, 27793175585, 31819707425, 36058671393,
  40926266145, 45506446113, 0, 0, 15729124674, 18631729938, 23211909906, 0, 32318438034,
  36344969874, 40926266130, 45506446098, 0, 0, 0, 18630611475, 0, 0,
  32318433699, 36344965539, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45400409447, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45400409448,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2019902241,
  0, 0, 2844152865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group61_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902162952759, group61_pathWords28, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group61_pathWords28.checked 17902162952759 = true from checked_of_cells (cells := group61_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w1656, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w3155, some w281, some w1421,
  some w79, some w141, none, none, some w17, some w349, some w15, some w373, some w3062, none, none, some w142,
  none, none, none, some w134, none, none, some w2673, some w324, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, some w1996, some w162, some w2174, none, none, none, none,
  none, some w671, some w21, none, none, some w588, none, none, none, none, none, none,
  some w96, some w23, none, some w3414, none, none, none, none, none, none, none, some w115,
  some w35, some w13188, none, none, none, none, none, none, none, none, some w348, some w1485,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, none, none, none, some w3650, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w10097
]
private def group61_pathWords29 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 509115323425, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 28078986273, 32373953569, 36344932641,
  40926265905, 45507564321, 0, 0, 15729124674, 18631729938, 23211909906, 27793175874, 31819707714,
  0, 0, 45507564306, 0, 0, 0, 18630611475, 0, 0,
  32318433699, 36344965539, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 36344932644, 40926261540, 45506441508, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43843229814, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43843229799, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 0,
  0, 0, 2844152609, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844152612
]⟩

private def group61_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902162952983, group61_pathWords29, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group61_pathWords29.checked 17902162952983 = true from checked_of_cells (cells := group61_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, none, some w2612, some w148, none, some w11, none, none,
  none, some w2, none, none, some w1117, none, none, none, none, none, none, none,
  some w1252, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w401, none, none, some w135, none, none, none, none, none, some w4, some w198, some w4410,
  none, some w1177, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w4655, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w342, some w14, none, some w820, none,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w510, none, some w484, none, none, some w1506, none, none, none, none,
  none, none, some w21, none, none, some w1676, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1054, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  some w1640, none, some w850, none, none, some w1918, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2281, none, some w515, none, none, some w3383,
  none, none, none, none, none, none, some w17454, none, none, some w14846, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group61_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 0, 517094939185, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  0, 0, 0, 0, 0, 0, 361337686435, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 581451813445, 0, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700454283655, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18631729953, 23211909921, 0, 31763634737, 0,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23229772068,
  0, 31819706660, 0, 0, 45507547940, 0, 0, 0, 0,
  0, 0, 32373936709, 0, 0, 45507547717, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 1451860769, 0, 1988731681,
  0, 0, 2844152865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1451860772, 0, 2023371044, 0, 0, 2844221732, 0, 0, 0,
  0, 0, 0, 2019635781, 0, 0, 2844136005, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group61_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902162953751, group61_pathWords30, 2, [0, 3, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group61_pathWords30.checked 17902162953751 = true from checked_of_cells (cells := group61_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w2612, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w135, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, none, some w820, some w4586,
  some w79, some w41, none, none, some w17, some w349, some w15, none, none, none, none, none,
  none, none, none, some w134, some w319, none, some w2673, some w324, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, some w266, none, some w474, none, none, none, none,
  none, some w671, some w21, none, none, some w588, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  some w1640, none, some w850, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2281, none, some w515, none, none, none,
  none, none, none, none, none, none, some w1139
]
private def group61_pathWords31 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517094939185, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 0, 31763634737, 36058602033,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 22588918179, 0,
  32318433699, 36344965539, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 36946650708, 0, 43798525524, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 1451860769, 0, 1988731681,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1451860772, 0, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333
]⟩

private def group61_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902162954775, group61_pathWords31, 3, [0, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group61_pathWords31.checked 17902162954775 = true from checked_of_cells (cells := group61_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w4187, some w182, some w2612, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w3869, some w97, some w3568, some w135, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, none, some w820, some w4586,
  some w79, some w41, none, none, some w17, some w349, some w15, none, none, none, none, none,
  none, none, none, some w134, some w6446, some w277, some w2673, some w324, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, some w407, some w343, some w474, none, none, none, none,
  none, some w671, some w21, some w284, some w7402, some w588, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  some w1640, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2281
]
private def group61_pathWords32 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361438419505, 434906896945, 517094939185, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  489956148820, 591146415700, 662249637460, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 0, 31763634737, 36058602033,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 22589901219, 27181681059,
  32318433699, 36344965539, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 36946736724, 41390601812, 43798525524, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 36946650981, 41390602341, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 1451860769, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1451860772
]⟩

private def group61_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902163018263, group61_pathWords32, 3, [0, 3, 4]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group61_pathWords32.checked 17902163018263 = true from checked_of_cells (cells := group61_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w4196, some w107, some w4037, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, some w198, none,
  none, some w3739, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, some w247, some w3331, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w2145, some w820, some w4357,
  some w418, some w41, none, none, some w17, some w349, some w15, none, some w7335, some w246, some w6503, none,
  none, none, none, some w134, none, none, some w2673, some w324, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, some w2294, some w28262, some w5595, none, none, none, none,
  none, some w671, some w21, some w27629, some w5026, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w27618,
  some w3675, some w5050, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w29351, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w850, none, none, some w6433, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group61_pathWords33 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 496765391905, 591152960545, 662356513825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 728105161285, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728103133495, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27181811505, 31763634737, 36813760305,
  41397146657, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 31047836994,
  36947060034, 41397282114, 0, 0, 0, 0, 18630611475, 0, 0,
  32318433699, 36344965539, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 36810487380, 39211992660, 45506572580, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 36091630149, 40910393925, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36058602039, 40908366135, 45506445879, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43881223209, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1988731681,
  0, 0, 2844160801, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group61_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902163083799, group61_pathWords33, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group61_pathWords33.checked 17902163083799 = true from checked_of_cells (cells := group61_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w2508, some w1, some w2131, none, some w19512, some w2612, some w148, none, some w11, none, none,
  none, some w2130, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w2688, some w155,
  some w2770, none, none, some w135, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w3320, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w2616, none, none, none, none, none,
  none, none, none, none, none, some w2702, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w3973, some w302, some w3977, some w4586,
  some w79, some w41, none, none, some w17, some w349, some w4143, some w303, some w5002, none, none, none,
  none, none, none, some w18101, none, some w18371, some w2673, some w324, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, none, some w474, none, none, none, none,
  none, some w671, some w21, none, none, some w588, none, none, none, none, none, none,
  some w96, some w23, some w1250, some w2899, none, none, none, none, none, none, none, some w286,
  some w35, some w19072, none, none, none, none, none, none, none, none, some w348, some w5577,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w23543,
  none, none, some w850, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515
]
private def group61_pathWords34 : PathTable 10 := ⟨#[
  0, 156085295665, 251665994785, 298341475105, 0, 448643897905, 517094939185, 581519448625, 0,
  728121033265, 0, 0, 0, 298341475090, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 375417090340, 435815067940,
  504266109220, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249428870, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428840, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386211465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23463568161, 27238441761, 31516631841, 36058602033,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 23463568146, 27238441746, 31516631826,
  0, 0, 0, 0, 0, 0, 18646340115, 0, 28040243619,
  32318433699, 36344965539, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390589302, 43774478166, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 43774477911, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774138216,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1165396257, 0, 0, 1988731681,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044
]⟩

private def group61_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902163477015, group61_pathWords34, 3, [0, 3, 6]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group61_pathWords34.checked 17902163477015 = true from checked_of_cells (cells := group61_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w2612, some w148, some w1561, some w11, none, none,
  none, some w2, none, none, none, none, some w1396, none, none, none, none, some w1490,
  none, none, some w1528, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w598, some w2368, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w1610, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w3007, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w4570, some w820, some w4586,
  some w79, some w41, none, none, some w17, some w349, some w15, none, none, none, some w11515, some w2026,
  none, none, none, some w134, some w3058, some w2167, some w4783, some w324, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, some w3997, some w1009, none, none, none, none,
  none, some w671, some w21, none, some w1057, some w5047, none, none, none, none, none, none,
  some w96, some w23, none, some w2219, none, none, none, none, none, none, none, some w115,
  some w35, some w2398, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w29174, none, none,
  none, none, none, none, none, none, none, none, none, none, some w11040, none,
  none, none, none, none, none, some w1918, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w14849
]
private def group61_pathWords35 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517094939185, 581519448625, 662268372865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  662255920450, 0, 0, 0, 0, 298089261475, 0, 0, 508217624995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662265427540, 726438278740, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728017028455, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700490077225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27181427073, 31763634737, 36058602033,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 0,
  0, 41390990658, 43780629826, 0, 0, 0, 18630611475, 23211354531, 27181287843,
  31763634195, 36344965539, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 39243511380, 43790136916, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 41391589221, 45402392421, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 45501064278, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45501007207, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43780559913, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 843409281, 0, 0, 0, 0,
  0, 0, 2844152865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2844152867
]⟩

private def group61_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902165049879, group61_pathWords35, 3, [0, 2, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group61_pathWords35.checked 17902165049879 = true from checked_of_cells (cells := group61_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w2612, some w148, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w907, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, none, some w2334, some w4586,
  some w2604, some w283, none, none, some w17, some w349, some w15, none, none, none, some w267, none,
  none, none, none, some w134, none, none, some w2673, some w324, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, some w1849, some w2900, none, none, none, none,
  none, some w671, some w21, none, none, some w1851, none, none, none, none, none, none,
  some w96, some w23, none, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w850, none, some w193, some w4320, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2113, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w12678
]
private def group61_pathWords36 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517094939185, 581519448625, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 726406821460, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 0, 31763634225, 36058602033,
  41398195233, 43896951841, 0, 0, 15729124674, 18631729938, 23211909906, 0, 0,
  0, 41398265154, 0, 0, 0, 0, 18630611475, 0, 0,
  32318433699, 36344965539, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 39212054100, 45402846804, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 0, 45400426341, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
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
  0, 2743489577
]⟩

private def group61_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902171341335, group61_pathWords36, 3, [0, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group61_pathWords36.checked 17902171341335 = true from checked_of_cells (cells := group61_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3180, none, some w132, some w148, none, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, some w198, none,
  some w196, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w1679, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w245, some w3660, some w4586,
  some w79, some w41, none, none, some w17, some w349, some w15, some w258, some w708, none, none, none,
  none, none, none, some w134, some w4990, none, some w1742, some w324, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, none, some w474, none, none, none, none,
  none, some w671, some w21, none, some w1484, some w734, none, none, none, none, none, none,
  some w96, some w23, some w882, some w3412, none, none, none, none, none, none, none, some w115,
  some w35, some w4823, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w850, none, none, some w1918, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group61_pathWords37 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371384818225, 0, 508224447265, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700391638375, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27188110113, 31764025905, 36058602033,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 27188110098, 31764027954,
  0, 0, 0, 0, 0, 0, 18630611475, 23211551139, 0,
  31764025875, 36344965539, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590070, 43774477398, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43798512999, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1988731681,
  0, 0, 2844152865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group61_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902179729943, group61_pathWords37, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group61_pathWords37.checked 17902179729943 = true from checked_of_cells (cells := group61_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1855, some w2612, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, some w135, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w2267, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w18370, some w275, some w4586,
  some w79, some w41, none, none, some w17, some w349, some w15, none, some w289, none, none, none,
  none, none, none, some w134, none, some w2596, some w2673, some w324, some w16, some w392, none, none,
  none, none, some w510, some w406, some w484, none, none, some w474, none, none, none, none,
  none, some w671, some w21, none, none, some w588, none, none, none, none, none, none,
  some w96, some w23, some w1710, some w1069, none, none, none, none, none, none, none, some w115,
  some w35, some w4821, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, none, some w850, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515
]
private def group61_pathWords38 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444617366065, 517094939185, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249429095, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 28005538353, 31768290081, 36058602033,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 31768290066,
  0, 0, 0, 0, 0, 0, 18630611475, 0, 27788585379,
  32318433699, 36344965539, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27256303908, 31819706660, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391773814, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774477671, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 0, 1988731681,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044
]⟩

private def group61_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902196507159, group61_pathWords38, 3, [0, 3, 6]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group61_pathWords38.checked 17902196507159 = true from checked_of_cells (cells := group61_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w1328, none, some w11, none, none,
  none, some w2, none, none, none, none, none, some w1103, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, some w109,
  none, none, none, some w6582, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, none, some w2539, some w7363,
  some w79, some w41, none, none, some w1268, some w683, some w15, none, none, none, none, some w8601,
  none, none, none, some w6888, none, none, some w2333, some w6131, some w16, some w176, none, none,
  none, none, some w1320, some w22, some w352, none, none, some w1746, none, none, none, none,
  none, some w146, some w21, none, none, some w1203, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w234, some w5046,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23394, none,
  none, none, none, some w751, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1223,
  none, some w4558, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1581
]
private def group61_pathWords39 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 581519424145, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 700507972930, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 0, 700507972900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 0, 31763610257, 36344838801,
  40926265905, 45507564577, 0, 0, 13313205570, 18630611250, 23211909906, 0, 0,
  0, 0, 43781748306, 0, 0, 0, 17807411475, 0, 0,
  31763601827, 36344830371, 40926265875, 45507564051, 0, 0, 0, 0, 23211873060,
  27793174820, 32373936724, 0, 0, 43781748308, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45385668216,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 844527761, 0, 0, 0, 0,
  2271560241, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271560211, 0, 2844222755, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735887992
]⟩

private def group61_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901827408535, group61_pathWords39, 3, [0, 2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group61_pathWords39.checked 17901827408535 = true from checked_of_cells (cells := group61_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, none, some w464, none, none,
  some w26, some w2, some w698, none, some w793, some w1044, none, some w50, none, none, none, none,
  some w609, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  some w72, none, none, some w461, none, none, none, none, none, some w31, none, some w5074,
  none, some w800, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w19873, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, none, none, some w1067,
  none, none, none, none, some w950, some w683, some w15, none, some w2444, some w1273, some w124, some w88,
  none, none, none, some w134, some w18170, none, some w7353, some w8534, some w123, some w93, none, none,
  none, none, some w787, some w82, some w4583, some w8531, none, some w1451, none, none, none, none,
  none, some w992, some w86, none, some w1288, some w1359, none, none, none, none, none, none,
  some w1022, some w90, none, none, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w17457, some w894, none, some w25089, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230, none, some w936, none, none, none, none, none, none,
  none, none, none, some w7292
]
private def group61_pathWords40 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 581519383090,
  0, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 581474857285, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700722715015, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 0, 0, 36946732353,
  0, 0, 0, 0, 13226113170, 18630611250, 23211909906, 0, 31763569202,
  36946658658, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22575347235, 0,
  32365761555, 36344961315, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 32364504660, 36342178580, 0, 45507552020, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 0, 40926064965, 45507551557, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2022786402, 2271559986, 0, 2736359266, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671, 0, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2836604536
]⟩

private def group61_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902364281359, group61_pathWords40, 3, [1, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group61_pathWords40.checked 17902364281359 = true from checked_of_cells (cells := group61_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, none, some w1328, none, some w11, none, none,
  none, some w2, none, none, none, none, none, some w1103, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w461, none, none, none, none, none, some w4, none, none,
  none, some w5630, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1739, some w1310, some w14, none, some w2539, none,
  some w79, some w41, none, none, some w1268, some w683, some w15, none, none, none, none, none,
  none, none, none, some w678, some w5243, none, some w2333, none, some w16, some w92, none, none,
  none, none, some w1320, some w22, some w4583, some w266, none, some w6516, none, none, none, none,
  none, some w1479, some w21, none, none, some w1203, none, none, none, none, none, none,
  some w1502, some w23, none, none, none, none, none, none, none, none, none, some w1467,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w1505, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w17255,
  some w1410, none, none, none, none, some w1815, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w9105, none, none, none, none, some w11210,
  none, none, none, none, none, none, none, none, none, some w1896
]
private def group61_pathWords41 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 0, 581519424145, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 700507972930, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700507972165, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13494548625, 17825307185, 23211909921, 0, 31763610257, 0,
  40926265905, 45507564577, 0, 0, 13313205570, 18630611250, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18630611235, 22588918035, 0,
  31763601827, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 32364504660, 36946650708, 0, 43781748260, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 0, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164065425, 1450744369, 0, 0,
  0, 0, 2844222001, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742052, 0, 0, 0, 0, 2836604500, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222021
]⟩

private def group61_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901827410455, group61_pathWords41, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group61_pathWords41.checked 17901827410455 = true from checked_of_cells (cells := group61_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, some w1328, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, some w1103, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w461, none, none, none, none, none, some w4, some w211, none,
  none, some w5632, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, none, some w340, some w14, none, none, none,
  none, some w41, none, none, none, some w359, some w15, none, none, none, none, some w29198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1320, none, none, none, none, some w1746, none, none, none, none,
  none, none, none, none, none, some w19086, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12442, none, some w6386,
  some w1410, none, none, none, none, some w1843, none, none, none, some w2799, some w12485, none,
  none, none, none, some w1760, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w9105, none, none, none, none, some w25090,
  none, none, none, none, none, none, none, none, none, some w25462
]
private def group61_pathWords42 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 581519424145, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 700507972930, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 0, 700643309125, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 0, 18916942625, 23211909921, 0, 0, 0,
  0, 45507564577, 0, 0, 0, 18916942610, 23211909906, 0, 0,
  0, 0, 43781748290, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211873060,
  0, 0, 0, 0, 43781748308, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 43781748293, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609646737, 0, 1182308913, 1450744369, 0, 0,
  0, 0, 2844222497, 0, 0, 0, 1164413202, 1416071442, 0,
  0, 0, 0, 2844222786, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742052, 0, 0, 0, 0, 2736359268, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2836604005
]⟩

private def group61_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901827416599, group61_pathWords42, 2, [0, 1, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group61_pathWords42.checked 17901827416599 = true from checked_of_cells (cells := group61_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, none, none, some w473, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, none, none, some w461, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w3711, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4561, some w691, some w2117, some w14, none, none, some w5017,
  none, some w5589, none, none, some w950, some w11268, some w15, some w12849, some w2444, some w13007, some w1091, some w88,
  none, none, none, some w134, none, some w5531, some w1166, some w8534, some w123, some w93, none, none,
  none, none, some w4989, some w82, none, some w2294, none, some w2083, none, none, none, none,
  none, some w5253, some w86, some w3839, none, some w739, none, none, none, none, none, none,
  some w5000, some w90, some w761, some w1434, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w3686, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w23419, none, none, none,
  none, some w894, none, some w1418, none, none, none, none, none, none, none, some w1295,
  none, some w25468, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group61_pathWords43 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 0, 0, 591152960530,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 580803236950, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11177256257, 13581641025, 18630289697, 23211909921, 0, 0, 36812842305,
  0, 45402776897, 0, 0, 13226113170, 18630289682, 23211909906, 27180762930, 31763569202,
  36796983090, 41397146642, 45507564562, 0, 0, 0, 18630611475, 0, 27180308595,
  31763540387, 36344961315, 40926265635, 45507564563, 0, 0, 0, 0, 23206728212,
  27793175060, 0, 36810487380, 0, 45400421972, 0, 0, 0, 0,
  0, 27710267717, 32373940549, 36300202309, 0, 45507354949, 0, 0, 0,
  0, 0, 0, 31047423062, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879055657, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 929382802, 0, 0, 0,
  0, 2271559986, 0, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 2271559971, 0, 2836682355, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group61_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902364410383, group61_pathWords43, 3, [1, 2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group61_pathWords43.checked 17902364410383 = true from checked_of_cells (cells := group61_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, some w1103, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w461, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w19632, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w17970, some w1739, some w2117, some w14, some w2145, some w820, some w4357,
  some w418, some w41, none, none, some w1268, some w11268, some w15, none, none, some w18659, none, some w19206,
  none, none, none, some w134, none, some w18270, some w2333, some w8535, some w16, some w92, none, none,
  none, none, some w18199, some w22, none, some w2294, none, some w2083, none, none, none, none,
  none, some w18316, some w21, some w18585, none, some w189, none, none, none, none, none, none,
  some w18406, some w23, some w181, some w523, none, none, none, none, none, none, none, some w1467,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w1505, some w37,
  none, none, none, none, none, none, none, none, none, some w19119, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23420, none,
  none, none, none, some w751, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1223,
  none, some w25503, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group61_pathWords44 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 700507972930, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 580803175510, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754327697, 13494548625, 18630289697, 23211909921, 27181811505, 31763634737, 36813760305,
  41397146657, 45507564577, 0, 0, 13313205570, 18630289682, 23211909906, 0, 0,
  36796065090, 0, 45385999682, 0, 0, 0, 18630611475, 0, 27181291635,
  31763601827, 36344965395, 40926265875, 45507564579, 0, 0, 0, 0, 23206727972,
  27793174820, 0, 36810487380, 0, 45400421972, 0, 0, 0, 0,
  0, 27710263877, 32373936709, 36300198469, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 31047361622, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879055897, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 929383057, 0, 0, 0, 0,
  2271560241, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271560211, 0, 2837730931, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group61_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902364410391, group61_pathWords44, 3, [0, 2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group61_pathWords44.checked 17902364410391 = true from checked_of_cells (cells := group61_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w1328, none, some w11, none, none,
  none, some w2, none, none, none, none, none, some w1103, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, some w461, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w2539, some w10207,
  some w79, some w41, none, none, some w1268, some w273, some w15, some w303, none, none, none, some w13173,
  none, none, none, some w678, none, some w18326, some w2333, some w12982, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, none, some w1746, none, none, none, none,
  none, some w1479, some w21, none, none, some w1203, none, none, none, none, none, none,
  some w1502, some w23, some w1250, some w6958, none, none, none, none, none, none, none, some w286,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w355, some w9391,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23392, none,
  none, none, none, some w751, none, some w1671, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1223,
  none, some w8465, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2018
]
private def group61_pathWords45 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 581519424145, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 700507972930, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 31763610257, 36327013009,
  40926265905, 45507564577, 0, 0, 13313205570, 18648507154, 23211909906, 27238441746, 0,
  0, 0, 43781748034, 0, 0, 0, 18630611235, 0, 27737069987,
  31763601827, 36327004579, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 0, 43781748308, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 0, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 41390589302, 43790206806, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45385663864,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 843413649, 0, 0, 0, 0,
  2271560241, 0, 2844218401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271560211, 0, 2844218403, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883640
]⟩

private def group61_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901827932695, group61_pathWords45, 3, [0, 2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group61_pathWords45.checked 17901827932695 = true from checked_of_cells (cells := group61_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w65, some w3299, some w3, none, none, none, none, some w443, some w464, none, none,
  some w26, some w2, none, none, some w624, some w1044, some w527, some w50, none, none, none, some w3699,
  none, none, some w417, some w279, none, some w3328, none, none, none, none, some w27, none,
  none, none, some w62, some w3735, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w15719, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, none, none, none,
  none, some w1204, none, none, some w950, some w683, some w15, some w1224, some w2444, none, some w124, some w88,
  none, none, none, some w134, some w7858, some w755, some w18431, some w8534, some w3998, some w93, none, none,
  none, none, some w787, some w82, none, none, some w6487, some w326, none, none, none, none,
  none, some w992, some w86, none, some w282, some w6964, none, none, none, none, none, none,
  some w1022, some w90, none, some w1055, none, none, none, none, none, none, none, some w904,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w7761, none, none, none,
  some w17419, none, none, none, none, none, none, none, none, none, some w17418
]
private def group61_pathWords46 : PathTable 10 := ⟨#[
  0, 153168078145, 251566449985, 298089816865, 0, 0, 0, 0, 662272697665,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 0, 508216715650, 581519383090,
  662251595650, 728121033010, 0, 0, 0, 298089322915, 0, 0, 508216641955,
  581519354275, 0, 726528316435, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 726170891860, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700758512665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 0, 0, 0,
  0, 43797407041, 0, 0, 13226113170, 18630611250, 23211909906, 27180378498, 31763569202,
  0, 40926265650, 45507564562, 0, 0, 0, 18630611475, 23211415971, 27180304803,
  31763568675, 36344961315, 39333549075, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 0, 0, 38976124500, 43774408276, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 0, 41390606181, 45385680741, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 0, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 826632066, 0, 0, 0,
  1985223042, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1985222947
]⟩

private def group61_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902368473615, group61_pathWords46, 3, [1, 2, 6]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group61_pathWords46.checked 17902368473615 = true from checked_of_cells (cells := group61_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w31046, some w1328, none, some w11, none, none,
  none, some w2, none, none, none, none, none, some w1103, none, none, none, none,
  none, none, some w31045, some w874, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w461, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w32763, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w489, none, none, none, some w2539, some w27617,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2333, some w27616, none, some w392, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1467,
  none, some w1347, none, none, none, none, none, none, none, none, none, some w29692,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23391, none,
  none, none, some w850, some w751, none, some w1918, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w10000, some w1223,
  none, some w14849, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7267, none, some w351, none, none, none, none, none, none,
  none, none, none, some w2245
]
private def group61_pathWords47 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517094914705, 581519424145, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 700507972930, 0, 0, 0, 0, 0, 0, 517094906275,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 726170621575, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729054753, 0, 0, 0, 31763610257, 36058577553,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  31763601827, 36058569123, 0, 45506445843, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 0, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45385663848,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 843409553, 0, 0, 0, 1988731681,
  2271560241, 0, 2844152865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2019901971, 2271560211, 0, 2844152867, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2299676007, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883624
]⟩

private def group61_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901894517271, group61_pathWords47, 2, [0, 2, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group61_pathWords47.checked 17901894517271 = true from checked_of_cells (cells := group61_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w529, none, none, none, some w117, none, none,
  some w26, some w2, some w285, some w600, none, none, none, some w579, none, none, none, some w476,
  none, none, none, none, none, some w0, none, none, none, none, some w27, some w109,
  none, none, none, some w3888, none, none, none, none, none, some w2997, none, none,
  none, none, none, none, none, none, none, none, some w3307, none, none, none,
  none, none, none, none, none, none, none, some w3309, none, none, none, none,
  none, none, none, none, none, none, some w3321, some w15743, none, none, none, none,
  none, none, none, none, none, some w3326, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, none, none, none, none,
  none, some w41, none, none, some w613, some w121, none, none, none, none, none, some w88,
  none, none, none, some w4984, none, none, none, none, none, some w176, none, none,
  none, none, none, none, none, none, none, some w920, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w5762, some w12453, some w2525,
  none, none, none, none, none, some w1119, none, none, some w11046, some w2959, none, none,
  none, none, none, some w1760, none, none, none, some w14479, none, none, none, none,
  none, some w4558, none, none, none, none, none, none, none, none, none, some w1198
]
private def group61_pathWords48 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690801985, 0, 0, 0,
  702637560865, 0, 0, 251665994770, 298089816850, 371390558530, 444690797650, 0, 0,
  0, 702637560850, 0, 0, 0, 279800416675, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 444690797140,
  0, 0, 0, 702637560340, 0, 0, 0, 0, 0,
  444690797605, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982995030, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146526055, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662251394680, 726675904120, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700417664905,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 0, 0, 0, 0,
  0, 45507564577, 0, 0, 15442793490, 18630611730, 0, 0, 0,
  0, 0, 45507564562, 0, 0, 0, 17487526035, 0, 0,
  0, 0, 0, 45507564051, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 45507564052, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 627542321, 965174561, 1164413233, 0, 0, 0,
  0, 0, 2844222753, 0, 0, 965174594, 1164413234, 0, 0,
  0, 0, 0, 2844222786, 0, 0, 0, 1112963219, 0,
  0, 0, 0, 0, 2844222755, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844222756
]⟩

private def group61_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632714911, group61_pathWords48, 2, [0, 1, 2, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group61_pathWords48.checked 17902632714911 = true from checked_of_cells (cells := group61_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w2683, none, some w3, none, some w989, none, none, none, some w13, none, none,
  some w26, some w2, some w824, some w600, none, none, none, some w12, none, none, none, some w476,
  none, none, none, none, none, some w56, none, none, none, none, some w27, some w109,
  none, none, none, some w3888, none, none, none, none, none, some w2307, none, none,
  none, none, none, none, none, none, none, none, some w2456, none, none, none,
  none, none, none, none, none, none, none, some w2458, none, none, none, none,
  none, none, none, none, none, none, some w2465, some w19935, none, none, none, none,
  none, none, none, none, none, some w2470, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w116, some w14, some w15038, some w1644, none,
  some w80, some w5863, none, none, some w613, some w121, some w15, some w1845, some w1270, none, some w85, some w88,
  none, none, none, some w4984, none, none, none, none, some w123, some w176, none, none,
  none, none, some w656, some w82, some w352, none, some w1116, some w920, none, none, none, none,
  none, some w146, some w7357, none, none, none, none, none, none, none, none, none,
  some w159, some w7928, none, none, none, none, none, none, none, none, none, some w200,
  some w8587, some w29768, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, some w5762, none, some w2525,
  none, none, none, none, none, some w1119, none, none, none, some w2959, none, none,
  none, none, none, some w7820, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1943
]
private def group61_pathWords49 : PathTable 10 := ⟨#[
  0, 160650863425, 0, 298089816865, 0, 444690810145, 0, 0, 0,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 444690797650, 0, 0,
  0, 728121033490, 0, 0, 0, 279800416675, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  0, 0, 0, 702637560340, 0, 0, 0, 0, 0,
  444690809125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983179350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591149475175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662298580600, 726723090040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701172639625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611745, 23211909921, 27792721185, 32373949729, 0,
  40926266145, 43914847521, 0, 0, 15442793490, 18630611730, 23211909906, 27793175570, 32373937234,
  0, 40926266130, 45507564562, 0, 0, 0, 17487526035, 0, 0,
  0, 0, 40926265635, 45507564051, 0, 0, 0, 0, 23211880980,
  27793175060, 32373936724, 0, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373948709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946842198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41393661287, 45420193127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 627542321, 0, 1164413233, 0, 0, 0,
  0, 0, 2844222753, 0, 0, 0, 1164413234, 0, 0,
  0, 0, 0, 2744677970, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2744677972
]⟩

private def group61_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632714927, group61_pathWords49, 3, [0, 1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group61_pathWords49.checked 17902632714927 = true from checked_of_cells (cells := group61_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w989, none, none, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, none, none, some w1113, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w448, some w1644, none,
  some w80, some w41, none, none, some w17, some w121, some w15, some w1763, none, none, some w85, some w204,
  none, none, none, some w522, none, none, none, none, some w16, some w176, none, none,
  none, none, some w156, some w22, some w352, none, some w1554, some w2218, none, none, none, none,
  none, some w146, some w21, none, none, none, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, some w187, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, some w5762, none, some w2525,
  none, none, none, none, none, some w1119, none, none, none, some w2959, none, none,
  none, none, none, some w1760, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1198
]
private def group61_pathWords50 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690810145, 0, 0, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 0, 728121024820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27793175585, 32373949729, 0,
  40926266145, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 27793175634, 0,
  0, 40926266130, 45507564594, 0, 0, 0, 17807411619, 0, 0,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 32373936724, 0, 40926257460, 43914847524, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 627542321, 0, 1164413233, 0, 0, 0,
  0, 0, 2844222753, 0, 0, 0, 1164413234, 0, 0,
  0, 0, 0, 2844222786, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844222756
]⟩

private def group61_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632714935, group61_pathWords50, 3, [0, 1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group61_pathWords50.checked 17902632714935 = true from checked_of_cells (cells := group61_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, none, none, none, some w117, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w344,
  none, none, none, some w5917, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w8496, some w1690, none,
  some w79, some w41, none, none, some w436, some w121, some w15, some w6907, some w1413, none, none, some w6523,
  none, none, none, some w9203, none, none, none, none, some w16, some w1251, none, none,
  none, none, some w156, some w22, some w895, none, some w1225, some w1131, none, none, none, none,
  none, some w400, some w21, none, none, none, none, none, none, none, none, none,
  some w479, some w23, none, none, none, none, none, none, none, none, none, some w662,
  some w35, some w187, none, none, none, none, none, none, none, none, some w711, some w6181,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, some w14442, none, some w2525,
  none, some w149, none, none, none, none, none, none, none, some w2959, none, some w312,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2426
]
private def group61_pathWords51 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 0, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  0, 0, 0, 702637560100, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792712785, 32373941329, 0,
  40926265905, 45507564577, 0, 0, 15729124626, 18630611730, 23211909906, 27792708930, 32373937474,
  0, 0, 43914847506, 0, 0, 0, 17739184275, 0, 0,
  0, 0, 40926265875, 45507563811, 0, 0, 0, 0, 23211880740,
  27793174820, 32373940564, 0, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 45418108536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 597194321, 0, 1164413233, 0, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 1164413234, 0, 1737073426,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737044260
]⟩

private def group61_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632714839, group61_pathWords51, 3, [0, 1, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group61_pathWords51.checked 17902632714839 = true from checked_of_cells (cells := group61_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w634, none, none, some w117, none, none,
  some w26, some w2, some w285, none, some w793, none, none, some w579, none, none, none, none,
  some w609, none, none, none, none, some w0, none, none, none, none, some w27, none,
  some w72, none, none, none, none, none, none, none, none, some w31, some w6991, none,
  none, some w4210, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, none, some w14, none, none, none,
  none, some w41, none, none, some w613, none, some w15, none, none, none, none, some w88,
  none, none, none, none, some w3824, none, none, none, none, some w7434, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1359, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3051, some w2655, none,
  some w1106, none, none, none, none, some w6421, none, none, some w11046, none, some w1840, none,
  none, none, none, some w1760, none, none, none, none, some w23660, none, none, none,
  none, some w2115, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1896
]
private def group61_pathWords52 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983069505, 0, 0,
  702637560865, 0, 0, 251665994770, 298089816850, 371390558530, 0, 517982995810, 0,
  0, 702637560850, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517982995045, 0, 0, 702637547845, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 0, 23211909921, 0, 0, 0,
  0, 45507564577, 0, 0, 15442793490, 0, 23211909906, 0, 0,
  0, 0, 45507564562, 0, 0, 0, 0, 22567876755, 0,
  0, 0, 0, 45507552275, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 45507551557, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 645438001, 983070241, 0, 1450742561, 0, 0,
  0, 0, 2744677921, 0, 0, 965174594, 0, 1450742546, 0,
  0, 0, 0, 2844222786, 0, 0, 0, 0, 1411807379,
  0, 0, 0, 0, 2844221971, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222021
]⟩

private def group61_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632716831, group61_pathWords52, 2, [0, 1, 2, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group61_pathWords52.checked 17902632716831 = true from checked_of_cells (cells := group61_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, none, none, none, none,
  some w26, some w2, some w698, none, some w793, none, none, some w579, none, none, none, some w1360,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, some w344,
  some w4026, none, none, some w32632, none, none, none, none, none, some w31, none, none,
  none, some w4210, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w613, some w121, some w15, none, none, none, none, some w88,
  none, none, none, some w12782, some w3824, none, none, none, none, some w93, none, none,
  none, none, some w656, none, none, none, none, some w6522, none, none, none, none,
  none, none, none, none, none, some w15409, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14463, some w2959, some w1840, none,
  none, none, none, some w1641, none, none, none, some w17236, some w23630, none, none, none,
  none, some w2115, none, none, none, none, some w8386, none, none, none, none, some w5514,
  none, none, none, none, none, none, none, none, none, some w6086
]
private def group61_pathWords53 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 0,
  0, 702637560850, 0, 0, 0, 296661518755, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  517983069460, 0, 0, 702637547860, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 702637547845, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15442793490, 18630611730, 23211909906, 0, 0,
  0, 0, 45507564562, 0, 0, 0, 18541344915, 22567876755, 0,
  0, 0, 0, 45507564563, 0, 0, 0, 0, 23211880980,
  0, 0, 0, 0, 43914846740, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 43914846741, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 965174546, 1164413234, 1450742546, 0,
  0, 0, 0, 2844222738, 0, 0, 0, 1093040275, 1361475731,
  0, 0, 0, 0, 2844221971, 0, 0, 0, 0,
  1450742548, 0, 0, 0, 0, 2844221972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844221973
]⟩

private def group61_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632716879, group61_pathWords53, 2, [1, 2, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group61_pathWords53.checked 17902632716879 = true from checked_of_cells (cells := group61_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w884, none, none, none, some w117, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1360,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w344,
  some w2182, none, none, some w5917, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w1955, none, none, none,
  none, none, none, none, none, none, none, some w1957, none, none, none, none,
  none, none, none, none, none, none, some w1958, some w15744, none, none, none, none,
  none, none, none, none, none, some w1959, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w8496, some w1690, none,
  some w79, some w41, none, none, some w436, some w121, some w15, some w6907, some w1413, none, none, some w6523,
  none, none, none, some w12782, some w2073, none, none, none, some w16, some w1251, none, none,
  none, none, some w156, some w22, some w15111, some w4163, some w1225, some w1131, none, none, none, none,
  none, some w400, some w21, none, none, some w15409, none, none, none, none, none, none,
  some w15110, some w3995, none, none, none, none, none, none, none, none, none, some w15208,
  some w4815, some w15449, none, none, none, none, none, none, none, none, some w15261, some w4010,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2655, some w5204,
  none, none, none, none, none, some w6421, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12461, none, none, none, none,
  none, some w2115, none, none, none, none, none, none, none, none, none, some w14807
]
private def group61_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690801745, 0, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 296661518755, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  517983000100, 0, 0, 702637560100, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982999590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146599015, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662252562040, 726677071480, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700436342665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792712785, 32373941329, 0,
  40926265905, 45507564577, 0, 0, 15729124626, 18630611730, 23211909906, 27792708930, 32373937474,
  0, 0, 43914847506, 0, 0, 0, 18541344915, 21783611811, 0,
  0, 0, 40926265875, 45507563811, 0, 0, 0, 0, 23211880740,
  27793174820, 32366482980, 36946662948, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 0, 0, 43914846741, 0, 0, 0,
  0, 0, 0, 32366482470, 36946662438, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827382375, 41390785127, 45417316967, 0,
  0, 0, 0, 0, 0, 0, 0, 39482304120, 43777271416,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983070241, 1114081585, 0, 0, 0,
  0, 0, 2744677921, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1114081699, 0,
  0, 0, 0, 0, 2844221971, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2838582820
]⟩

private def group61_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632716887, group61_pathWords54, 3, [0, 2, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group61_pathWords54.checked 17902632716887 = true from checked_of_cells (cells := group61_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w65, some w3862, some w3, none, some w529, some w634, none, none, some w15727, none, none,
  some w26, some w2, some w698, some w600, some w793, none, none, some w579, none, none, none, some w476,
  some w609, none, none, none, none, some w3890, none, none, none, none, some w27, some w109,
  some w72, none, none, some w3888, none, none, none, none, none, some w31, none, none,
  none, some w4210, none, none, none, none, none, none, some w4642, none, none, none,
  none, none, none, none, none, none, none, some w5081, none, none, none, none,
  none, none, none, none, none, none, some w5085, some w19929, none, none, none, none,
  none, none, none, none, none, some w5091, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w613, some w121, some w15, none, none, none, none, some w88,
  none, none, none, some w4984, some w3824, none, none, none, none, some w176, none, none,
  none, none, some w656, none, none, none, none, some w920, none, none, none, none,
  none, none, none, none, none, some w1359, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4114, some w2959, some w1840, none,
  none, none, none, some w7820, none, none, none, some w17236, some w11060, none, none, none,
  none, some w2115, none, none, none, none, some w8386, none, none, none, none, some w5514,
  none, none, none, none, none, none, none, none, none, some w17821
]
private def group61_pathWords55 : PathTable 10 := ⟨#[
  0, 153168078145, 251665982785, 298089816865, 0, 444690801985, 517983069505, 0, 0,
  702637548865, 0, 0, 251665994770, 298089816850, 361107130210, 444690797650, 517982995810, 0,
  0, 702637560850, 0, 0, 0, 279800416675, 361086028195, 0, 0,
  0, 0, 728120841235, 0, 0, 0, 0, 371390558740, 444690797140,
  517982987860, 0, 0, 702637560340, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 702637547845, 0, 0, 0, 0,
  0, 0, 517982995750, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146537575, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662251579000, 726676088440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420614025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15442793490, 18630611730, 23211909906, 0, 0,
  0, 0, 45507564562, 0, 0, 0, 17487526035, 22567876755, 0,
  0, 0, 0, 45507564051, 0, 0, 0, 0, 23211880980,
  0, 0, 0, 0, 45507564052, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 45507551557, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070290, 1164413234, 1450742546, 0,
  0, 0, 0, 2744677970, 0, 0, 0, 1093040275, 1382517155,
  0, 0, 0, 0, 2844221971, 0, 0, 0, 0,
  1450742548, 0, 0, 0, 0, 2844221972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2744677925
]⟩

private def group61_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632716943, group61_pathWords55, 2, [1, 2, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group61_pathWords55.checked 17902632716943 = true from checked_of_cells (cells := group61_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w2905, none, some w3, none, none, some w634, none, none, some w3205, none, none,
  some w26, some w2, some w698, some w477, some w793, none, none, some w579, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w2909, none, none, some w397, none, none, none, none, none, some w31, none, none,
  none, some w4210, none, none, none, none, none, none, some w2772, none, none, none,
  none, none, none, none, none, none, none, some w2915, none, none, none, none,
  none, none, none, none, none, none, some w2922, some w11771, none, none, none, none,
  none, none, none, none, none, some w2925, none, none, none, none, none, none,
  none, none, none, none, none, some w12759, some w130, some w116, some w14, some w2252, some w2751, some w1067,
  some w4603, some w141, none, none, some w613, some w121, some w15, some w3831, some w851, some w1273, some w124, some w142,
  none, none, none, some w1173, some w3824, none, none, none, some w123, some w93, none, none,
  none, none, some w656, some w82, some w15113, some w4165, some w684, some w6522, none, none, none, none,
  none, some w773, some w86, none, some w1288, some w919, none, none, none, none, none, none,
  some w12938, some w3843, none, none, none, none, none, none, none, none, none, some w13012,
  some w4817, some w11600, none, none, none, none, none, none, none, none, some w13072, some w3685,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2959, some w1840, none,
  none, none, none, some w2207, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w8386, none, none, none, none, some w25520,
  none, none, none, none, none, none, none, none, none, some w3520
]
private def group61_pathWords56 : PathTable 10 := ⟨#[
  0, 165232129345, 0, 298089816865, 0, 0, 517983069505, 0, 0,
  728120833345, 0, 0, 251665994770, 298089816850, 361107130210, 444690813970, 517982995810, 0,
  0, 702637560850, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983265300, 0, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 702637547845, 0, 0, 0, 0,
  0, 0, 517983256870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591150715495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662318425720, 726742935160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701490161545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10326979905, 15729124673, 18630611745, 23211909921, 27793175873, 32373954081, 36946732353,
  40926065985, 45507564321, 0, 0, 15442793490, 18630611730, 23211909906, 27792725010, 32373953554,
  36946658658, 40926265650, 45507564306, 0, 0, 0, 17488644515, 22567876755, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 32366748180, 36946928148, 40926261780, 43914846740, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 40926064965, 45507551541, 0, 0, 0,
  0, 0, 0, 32366739750, 36946919718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36831498855, 41394901607, 45421433447, 0,
  0, 0, 0, 0, 0, 0, 0, 39548167800, 43843135096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164413234, 1450742546, 0,
  0, 0, 0, 2844222770, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742548, 0, 0, 0, 0, 2838848020, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222005
]⟩

private def group61_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632717071, group61_pathWords56, 3, [1, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group61_pathWords56.checked 17902632717071 = true from checked_of_cells (cells := group61_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w1558, none, none, some w117, none, none,
  none, some w2, none, none, some w1117, none, none, none, none, none, none, none,
  some w1252, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w401, none, none, none, none, none, none, none, none, some w4, some w3561, none,
  none, some w10468, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, some w15112, some w2123,
  some w79, some w41, none, none, some w17, some w121, some w15, none, some w12937, some w1693, none, some w456,
  none, none, none, some w2741, some w14954, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, some w3985, some w1109, none, some w11587, none, none, none, none,
  none, some w191, some w21, some w4794, some w1709, some w1676, none, none, none, none, none, none,
  some w222, some w23, none, none, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w5204,
  some w1106, none, some w10008, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1916, none, some w515, none, none, none,
  none, none, none, none, none, none, some w3378
]
private def group61_pathWords57 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983061345, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  0, 0, 0, 0, 0, 0, 361337686435, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517983003205, 0, 0, 702637544005, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 32366544225, 36946724193,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32366486850,
  36946666818, 0, 43914847554, 0, 0, 0, 17740302755, 22583605395, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32373937700, 36946712148, 0, 43914846500, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946666053, 40925999685, 45507547717, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1114081585, 1450742561, 0, 2023371361,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742564, 0, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2022904389
]⟩

private def group61_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632717847, group61_pathWords57, 3, [0, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group61_pathWords57.checked 17902632717847 = true from checked_of_cells (cells := group61_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, none, some w3333, none, none,
  some w26, some w2, none, some w600, some w422, none, none, some w579, none, none, none, some w476,
  none, none, none, none, none, some w56, none, none, none, none, some w27, some w109,
  some w2692, none, none, some w3888, none, none, none, none, none, some w31, none, none,
  none, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w116, some w14, some w6114, some w1673, none,
  some w6150, some w5863, none, none, some w613, some w121, some w15, some w5811, some w3159, some w607, some w124, some w88,
  none, none, none, some w4984, none, none, none, none, some w123, some w176, none, none,
  none, none, some w656, some w82, some w12939, some w3996, some w1116, some w546, none, none, none, none,
  none, some w146, some w86, none, some w564, some w897, none, none, none, none, none, none,
  some w159, some w90, none, none, none, none, none, none, none, none, none, some w200,
  some w113, some w795, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4114, some w2959, none, none,
  none, none, none, some w806, none, none, none, some w2063, none, none, none, none,
  none, some w4558, none, none, none, none, none, none, none, none, none, some w25526
]
private def group61_pathWords58 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 0,
  728120894785, 0, 0, 251665994770, 298089816850, 0, 444690797650, 517983327250, 0,
  0, 702637560850, 0, 0, 0, 279800416675, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  517983326740, 0, 0, 702637560340, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611745, 23211909921, 27792713025, 32373957921, 0,
  40926127425, 43914847521, 0, 0, 15442793490, 18630611730, 23211909906, 27792708690, 32366810130,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 17487526035, 0, 0,
  0, 0, 40926265635, 45507564051, 0, 0, 0, 0, 23211880980,
  27793175060, 32366809620, 36946989588, 40926257940, 45507555860, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 40926126405, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070290, 1164413234, 0, 0,
  0, 0, 0, 2844222226, 0, 0, 0, 1164413347, 0,
  0, 0, 0, 0, 2844222755, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2838909460
]⟩

private def group61_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632718991, group61_pathWords58, 3, [1, 2, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group61_pathWords58.checked 17902632718991 = true from checked_of_cells (cells := group61_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, none, none, none, none,
  some w26, some w2, some w698, none, some w422, none, none, some w579, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w72, none, none, none, none, none, none, none, none, some w31, some w2835, none,
  none, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w130, some w116, some w14, none, some w5546, some w1067,
  none, some w2765, none, none, some w613, some w121, some w15, none, some w3159, some w607, some w124, some w88,
  none, none, none, some w1173, some w3824, none, none, none, some w123, some w93, none, none,
  none, none, some w656, some w82, some w3401, some w266, none, some w546, none, none, none, none,
  none, some w773, some w86, some w3540, some w564, some w1359, none, none, none, none, none, none,
  some w832, some w90, none, none, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1840, none,
  none, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17890
]
private def group61_pathWords59 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517983327250, 0,
  0, 702637560850, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983314245, 0, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 15729124673, 18630611745, 23211909921, 0, 32366552385, 36946732353,
  0, 43914847553, 0, 0, 15442793490, 18630611730, 23211909906, 0, 32366810130,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 17488644515, 22567876755, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 32373957140, 36946650708, 0, 45507555860, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36946977093, 40926126405, 45507551557, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450742546, 0,
  0, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2838896965
]⟩

private def group61_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632720911, group61_pathWords59, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group61_pathWords59.checked 17902632720911 = true from checked_of_cells (cells := group61_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w1452, some w4628, some w3, some w137, some w529, some w8040, none, none, some w32634, none, none,
  some w26, some w2, some w136, some w600, some w6992, none, none, some w579, none, none, none, some w476,
  some w6974, none, none, none, none, some w4664, none, none, none, none, some w27, some w109,
  some w1699, none, none, some w3888, none, none, none, none, none, some w31, some w833, none,
  none, some w32633, none, none, none, none, none, none, some w1454, none, none, none,
  none, none, none, none, none, none, none, some w1529, none, none, none, none,
  none, none, none, none, none, none, some w1512, some w7021, none, none, none, none,
  none, none, none, none, none, some w1532, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w121, some w1412, none, none, none, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w656, none, none, none, none, some w920, none, none, none, none,
  none, none, none, none, none, some w9412, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7770, some w1840, none,
  none, none, none, some w2964, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w8386, none, none, none, none, some w1943,
  none, none, none, none, none, none, none, none, none, some w3264
]
private def group61_pathWords60 : PathTable 10 := ⟨#[
  0, 160096098865, 251665990945, 298089816865, 362514326305, 444690801985, 517983065665, 0, 0,
  702637557025, 0, 0, 251665994770, 298089816850, 362514326290, 444690797650, 517982996050, 0,
  0, 702637560850, 0, 0, 0, 279800416675, 352529648035, 0, 0,
  0, 0, 728120971795, 0, 0, 0, 0, 371390558740, 444690797140,
  517982987620, 0, 0, 702637560340, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 0, 0, 702637556005, 0, 0, 0, 0,
  0, 0, 517982987590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146407015, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249490040, 726673999480, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700387190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18630611730, 22657143570, 0, 0,
  0, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211880980,
  0, 0, 0, 0, 45507564052, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 45507559717, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1182307090, 1450742546, 0,
  0, 0, 0, 2844222482, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742548, 0, 0, 0, 0, 2744677972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2744677957
]⟩

private def group61_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632723087, group61_pathWords60, 2, [1, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group61_pathWords60.checked 17902632723087 = true from checked_of_cells (cells := group61_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w100, some w3873, none, none, some w2624, none, none,
  none, some w2, some w136, none, none, none, none, some w2623, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, some w211, none,
  none, some w3012, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, none, some w116, some w1319, none, none, none,
  none, some w141, none, none, none, some w121, some w1412, none, none, none, none, some w142,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w156, none, none, none, none, some w365, none, none, none, none,
  none, none, none, none, none, some w4388, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4529, none, some w3508,
  some w1106, none, none, none, none, some w25522, none, none, none, some w7770, some w1840, none,
  none, none, none, some w2207, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1916, none, none, none, none, some w1943,
  none, none, none, none, none, none, none, none, none, some w3264
]
private def group61_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 444690813985, 517983265825, 0, 0,
  728120972065, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 728120972050, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 0, 728120959285, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 0, 18630611745, 22657143585, 0, 0, 0,
  0, 45507564321, 0, 0, 0, 18630611730, 22657143570, 0, 0,
  0, 0, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211880740,
  0, 0, 0, 0, 45507564324, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 45507559989, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 610765105, 0, 1182307105, 1450742561, 0, 0,
  0, 0, 2838848545, 0, 0, 0, 1182307090, 1450742546, 0,
  0, 0, 0, 2844222770, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742564, 0, 0, 0, 0, 2744677972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2744677957
]⟩

private def group61_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632723223, group61_pathWords61, 2, [0, 1, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group61_pathWords61.checked 17902632723223 = true from checked_of_cells (cells := group61_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w137, none, some w634, none, none, none, none, none,
  some w26, some w2, some w136, none, some w793, none, none, some w579, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w72, none, none, none, none, none, none, none, none, some w31, some w1244, none,
  none, some w4210, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, none, some w116, some w1319, none, some w5546, none,
  none, none, none, none, none, some w121, some w1412, none, some w9273, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w656, none, some w1481, none, none, none, none, none, none, none,
  none, none, some w86, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3051, none, some w3508,
  some w1106, none, some w24125, none, none, none, none, none, none, some w7770, some w1840, none,
  some w24124, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w8386, none, some w1685, none, none, none,
  none, none, none, none, none, none, some w10003
]
private def group61_pathWords62 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 362514326305, 0, 517983069505, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 0, 517982995810, 0,
  0, 702637560850, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517982987845, 0, 0, 702637547845, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 0, 18630611745, 22657143585, 0, 32366552385, 0,
  0, 0, 0, 0, 0, 18630611730, 22657143570, 0, 32373937250,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211880980,
  0, 32366470740, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 645438001, 0, 1182307105, 1450742561, 0, 2022909505,
  0, 0, 0, 0, 0, 0, 1182307090, 1450742546, 0,
  2022904930, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742548, 0, 2023371284, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2022908229
]⟩

private def group61_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632725007, group61_pathWords62, 2, [0, 1, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group61_pathWords62.checked 17902632725007 = true from checked_of_cells (cells := group61_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group61_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w182, none, some w499, none, some w117, none, none,
  some w26, some w2, some w285, some w636, none, some w549, none, some w579, none, none, none, none,
  none, some w458, none, none, none, some w0, none, none, none, none, some w27, none,
  none, some w97, none, none, none, none, none, none, none, some w31, none, some w4414,
  none, none, none, none, none, none, none, none, some w34, none, none, some w3573,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1969, none, some w4160,
  some w79, some w41, none, none, some w613, some w121, some w15, some w1035, none, some w6135, some w124, some w88,
  none, none, none, none, some w767, some w3654, none, none, some w16, some w93, none, none,
  none, none, some w656, some w82, none, some w1285, some w343, some w1526, none, none, none, none,
  none, some w773, some w86, some w284, some w7405, some w5585, none, none, none, none, none, none,
  some w832, some w90, some w774, some w943, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w11046, none, none, some w312,
  none, none, none, some w1760, none, none, none, none, none, some w23822, none, none,
  none, some w11236, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2383
]
private def group61_pathWords63 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 434906896945, 0, 591147787585, 0,
  702637560865, 0, 0, 251665994770, 298089816850, 371390558530, 434886056050, 0, 591146538610,
  0, 702637560850, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591146526565, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 702637282390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181680945, 0, 36828570945,
  40926265905, 45507564577, 0, 0, 15442793490, 18630611730, 23211909906, 27793174850, 0,
  36827321970, 40926265650, 45507564562, 0, 0, 0, 0, 22567946659, 27180300435,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 36827199060, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36946650981, 41390712677, 43914830149, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 965174594, 0, 0, 1737073426,
  0, 0, 0, 2844222786, 0, 0, 0, 0, 0,
  1698855059, 0, 0, 0, 2844206099, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2838631510
]⟩

private def group61_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632780319, group61_pathWords63, 3, [1, 2, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group61_pathWords63.checked 17902632780319 = true from checked_of_cells (cells := group61_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch13 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group61_seed0, group61_seed1, group61_seed2, group61_seed3, group61_seed4, group61_seed5, group61_seed6, group61_seed7, group61_seed8, group61_seed9, group61_seed10, group61_seed11, group61_seed12, group61_seed13, group61_seed14, group61_seed15, group61_seed16, group61_seed17, group61_seed18, group61_seed19, group61_seed20, group61_seed21, group61_seed22, group61_seed23, group61_seed24, group61_seed25, group61_seed26, group61_seed27, group61_seed28, group61_seed29, group61_seed30, group61_seed31, group61_seed32, group61_seed33, group61_seed34, group61_seed35, group61_seed36, group61_seed37, group61_seed38, group61_seed39, group61_seed40, group61_seed41, group61_seed42, group61_seed43, group61_seed44, group61_seed45, group61_seed46, group61_seed47, group61_seed48, group61_seed49, group61_seed50, group61_seed51, group61_seed52, group61_seed53, group61_seed54, group61_seed55, group61_seed56, group61_seed57, group61_seed58, group61_seed59, group61_seed60, group61_seed61, group61_seed62, group61_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end
