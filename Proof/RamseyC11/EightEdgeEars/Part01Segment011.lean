module
import Lean
import all RamseyC11.CliqueEarChecking

import all RamseyC11.EightEdgeEars.Part01Segment010


section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group58_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, some w6573, none, none, none,
  some w26, some w2, some w698, none, some w793, none, some w7007, some w50, none, none, none, none,
  some w609, none, some w6989, none, none, some w56, none, none, none, none, some w27, none,
  some w699, none, some w757, none, none, none, none, none, none, some w31, some w944, none,
  none, some w800, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, some w13425, some w6599, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2965, none, some w342, none, none, some w275, none,
  some w28742, none, none, none, none, some w349, none, none, some w289, none, some w124, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1672, none, some w18944, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w7394, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14452, none, some w1008,
  none, none, some w850, none, some w11163, none, none, none, none, some w2064, none, none,
  some w2427, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w1685, none, some w14690, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w11149
]
private def group58_pathWords0 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 662270608705,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 0,
  662251603810, 728121033010, 0, 0, 0, 0, 361086028195, 0, 507364346275,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 662249568340, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157735, 728085115495, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573000513, 0, 18631729953, 0, 0, 31768290081, 0,
  41391916353, 0, 0, 0, 0, 18631729938, 0, 0, 31768290066,
  0, 40926265650, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 31819706900, 0, 41390598228, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40890348135, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 643340849, 0, 1166648097, 0, 0, 1988731681,
  0, 2586993985, 0, 0, 0, 0, 1166648082, 0, 0,
  1988731666, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371284, 0, 2555781908, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2555646567
]⟩

private def group58_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901659638287, group58_pathWords0, 2, [0, 1, 3, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group58_pathWords0.checked 17901659638287 = true from checked_of_cells (cells := group58_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w1543, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, some w757, none, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w2267, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w5803, some w275, none,
  some w79, some w41, none, none, some w17, some w349, some w15, none, some w289, none, none, none,
  none, none, none, none, some w319, none, some w3659, none, some w16, some w392, none, none,
  none, none, some w510, some w406, some w484, some w266, some w18944, some w6511, none, none, none, none,
  none, some w671, some w21, none, some w4610, none, none, none, none, none, none, none,
  some w96, some w23, some w1710, some w1069, none, none, none, none, none, none, none, some w115,
  some w35, some w5578, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  some w1640, none, some w850, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w14532, none, some w515, none, none, none,
  none, none, none, none, none, none, some w1139
]
private def group58_pathWords1 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 507415927345, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 662249568340, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249429095, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 26379590193, 31768290081, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 31768290066,
  0, 0, 0, 0, 0, 0, 0, 22588918179, 0,
  31713495459, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27256303908, 31819706660, 36946650708, 41390598228, 43774277716, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 41390598021, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391773814, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138471, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 1451860769, 0, 1988731681,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1486500132, 0, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333
]⟩

private def group58_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901659638295, group58_pathWords1, 3, [0, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group58_pathWords1.checked 17901659638295 = true from checked_of_cells (cells := group58_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, none, some w695, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, none, none, none, none, none, none, some w4, some w198, none,
  none, some w18, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w2267, some w309, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w2806, some w275, some w188,
  some w28790, some w41, none, none, some w17, some w349, some w15, none, some w289, none, some w3680, none,
  none, none, none, none, none, none, none, none, some w16, some w392, none, none,
  none, none, some w510, some w406, some w484, none, none, some w2550, none, none, none, none,
  none, some w671, some w21, none, some w160, some w2084, none, none, none, none, none, none,
  some w96, some w23, some w1710, some w2303, none, none, none, none, none, none, none, some w115,
  some w2393, some w4183, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w850, none, some w2017, some w2962, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w17652, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group58_pathWords2 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 0, 662338819105,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249429095, 728085173095, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 26752865313, 31768290081, 36946990113,
  41396229153, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 31768290066,
  0, 41396176194, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27256303908, 31819706660, 0, 0, 45505458468, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 40926122565, 45506302533, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391773814, 45505323318, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40890405735, 45505323879, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1988731681,
  0, 2587251745, 2844091169, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2555650919, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group58_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901659640343, group58_pathWords2, 3, [0, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group58_pathWords2.checked 17901659640343 = true from checked_of_cells (cells := group58_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w4187, some w3185, some w5065, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w2259,
  some w112, some w97, some w3568, none, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w2267, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w2967, some w489, some w342, some w14, none, some w275, none,
  some w79, some w41, none, none, some w17, some w349, some w15, none, some w289, none, none, none,
  none, none, none, some w5235, some w6446, some w4572, some w7333, none, some w16, some w392, none, none,
  none, none, some w510, some w406, some w484, some w407, some w343, some w7416, none, none, none, none,
  none, some w671, some w21, some w284, some w7402, none, none, none, none, none, none, none,
  some w96, some w23, some w6498, some w1069, none, none, none, none, none, none, none, some w115,
  some w35, some w5578, none, none, none, none, none, none, none, none, some w2897, some w37,
  none, none, none, none, none, none, none, none, none, some w2988, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, none, some w5223, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group58_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361438419505, 442991417905, 490790754865, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 442939119700,
  508292641060, 591146415700, 662249637460, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249429095, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575452721, 15729054753, 18631729953, 23211909921, 0, 31768290081, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 31768290066,
  0, 0, 0, 0, 0, 0, 17840834979, 22589901219, 27686963619,
  30674422179, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27256303908, 31819706660, 36946736724, 41390601812, 43774346836, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 36946650981, 41390602341, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390602326, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138471, 0,
  0, 0, 0, 0, 0, 0, 0, 41390601816, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774338441, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 0, 2586998356, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group58_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901659701783, group58_pathWords3, 3, [3, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group58_pathWords3.checked 17901659701783 = true from checked_of_cells (cells := group58_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2002, some w4196, some w107, some w4037, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, some w1220, none, none, none, none, none, some w4, some w198, none,
  none, some w3739, none, none, none, none, none, none, some w5, none, some w129, some w91,
  none, none, none, none, none, none, none, some w6, some w2267, some w3331, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, none, some w275, none,
  some w418, some w2153, none, none, some w17, some w349, some w15, some w5533, some w289, some w246, some w6503, some w2173,
  none, none, none, none, none, none, none, none, some w16, some w392, none, none,
  none, none, some w510, some w406, some w484, none, some w2679, some w5595, none, none, none, none,
  none, some w671, some w21, none, some w5026, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w3675, some w2606, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w23955, none, some w612, some w11188, none, none, none, none,
  none, none, none, none, some w24685, some w17942, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group58_pathWords4 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 443364693025, 496765391905, 591152960545, 662356513825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 728087605540, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 728105161285, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249429095, 728103133495, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 0, 31768290081, 0,
  41397146657, 45505475361, 0, 0, 15729124674, 18631729938, 23211909906, 27710293314, 31768290066,
  36947060034, 41397282114, 45505475346, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27256303908, 31819706660, 0, 40892838180, 45506572580, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 40910393925, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40908366135, 45505323319, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 1930577286, 0, 2586911830, 2737068150, 0,
  0, 0, 0, 0, 0, 0, 0, 2555650359, 2844082743,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group58_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901659767319, group58_pathWords4, 3, [5, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 34
  validPaths := (show group58_pathWords4.checked 17901659767319 = true from checked_of_cells (cells := group58_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, none, none, none,
  some w26, some w2, none, none, some w624, none, some w527, some w50, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  some w699, none, some w62, none, none, none, none, none, none, some w31, some w944, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, some w13425, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2965, some w130, some w342, some w14, none, some w275, none,
  some w8585, some w1204, none, none, some w1570, some w349, some w15, some w1224, some w289, none, some w124, some w88,
  none, none, none, none, none, some w755, none, none, some w123, some w93, none, none,
  none, none, some w1687, some w986, some w1672, none, some w584, some w326, none, none, none, none,
  none, some w1816, some w86, none, some w282, none, none, none, none, none, none, none,
  some w232, some w90, some w4612, some w1055, none, none, none, none, none, none, none, some w268,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w1576, some w114,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2112, some w936, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1992
]
private def group58_pathWords5 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 508216715650, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157735, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573000513, 15729124673, 18631729953, 23211909921, 0, 31768290081, 0,
  41392039233, 43797407041, 0, 0, 15729054738, 18631729938, 23211909906, 27180378498, 31768290066,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 0, 27180304803,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23229772308,
  27256304148, 31819706900, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 28078973253, 32373940549, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41390725238, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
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
  0, 2736866697
]⟩

private def group58_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901663830543, group58_pathWords5, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group58_pathWords5.checked 17901663830543 = true from checked_of_cells (cells := group58_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w884, none, some w148, none, some w11, none, none,
  some w26, some w2, some w285, some w661, none, some w453, none, some w50, none, none, none, some w1026,
  none, none, none, some w279, none, some w0, none, none, none, none, some w27, some w344,
  none, some w3433, none, some w4209, none, none, none, none, none, some w10402, none, none,
  none, some w6580, none, none, none, none, none, none, some w11699, none, none, some w3444,
  none, none, none, none, none, none, none, some w11720, none, none, none, none,
  none, none, none, none, none, none, some w11748, some w411, none, none, none, none,
  none, none, none, none, none, some w11762, none, none, none, none, none, none,
  none, none, none, none, none, some w971, none, none, some w14, some w1249, none, none,
  none, some w41, none, none, none, none, some w15, some w1035, none, none, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w400, none, none, none, some w588, none, none, none, none, none, none,
  none, none, none, some w9376, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w5203, none, none,
  some w4117, some w149, none, none, none, some w2664, none, none, none, none, some w829, some w312,
  none, none, none, some w1641, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w14556, none, none, none, some w4550, none, none,
  none, none, none, none, none, none, none, some w1738
]
private def group58_pathWords6 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690801745, 0, 581519448625, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 444690797890, 0, 581519358610,
  0, 728121033010, 0, 0, 0, 283826948515, 0, 0, 0,
  581519354275, 0, 728121033235, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 581516372260, 0, 700776408340, 0, 0, 0, 0, 0,
  444690801685, 0, 0, 0, 700417935205, 0, 0, 0, 0,
  0, 0, 517983060310, 0, 0, 700436355190, 0, 0, 0,
  0, 0, 0, 0, 591147570535, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662268106360, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700685051785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 0, 0, 23211909921, 27793175105, 0, 0,
  0, 45507564577, 0, 0, 0, 0, 23211909906, 27793174850, 0,
  0, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175061, 0, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 43776120950, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 696739137, 0, 0, 1450742321, 1737073441, 0,
  0, 0, 2844222785, 0, 0, 0, 0, 1450744370, 1737073426,
  0, 0, 0, 2844222738, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737040661, 0, 0, 0, 2737407845, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2837648470
]⟩

private def group58_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095843935, group58_pathWords6, 2, [0, 1, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group58_pathWords6.checked 17902095843935 = true from checked_of_cells (cells := group58_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w1472, none, some w13, none, none,
  some w26, some w2, some w824, some w1491, none, some w453, none, some w12, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, some w344,
  none, some w31409, none, some w4209, none, none, none, none, none, some w31, none, none,
  none, some w3008, none, none, none, none, none, none, some w34, none, none, some w19879,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w32785, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w51, some w15, some w1845, none, none, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w787, some w82, none, none, none, some w3550, none, none, none, none,
  none, some w400, none, none, none, some w588, none, none, none, none, none, none,
  none, none, none, some w9384, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w11051, some w829, some w312,
  none, none, none, some w1641, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6389, some w8396, none, none, none, some w3521,
  none, none, none, none, none, some w14556, none, none, none, some w4550, none, none,
  none, none, none, none, none, none, none, some w25482
]
private def group58_pathWords7 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 581519517985, 0,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 444690810130, 0, 581519358610,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 581516302900, 0, 700776408340, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 701172909925, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 701238515830, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726440957560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18630613554, 23211909906, 27793175570, 0,
  0, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211877140,
  27793175060, 0, 0, 0, 45507563828, 0, 0, 0, 0,
  0, 27793175061, 0, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 43823306870, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1096186002, 1450744370, 1737073426,
  0, 0, 0, 2844222738, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742292, 1737040660, 0, 0, 0, 2844222740, 0, 0, 0,
  0, 0, 1737040661, 0, 0, 0, 2737407845, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2837659990
]⟩

private def group58_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095843951, group58_pathWords7, 2, [1, 3, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group58_pathWords7.checked 17902095843951 = true from checked_of_cells (cells := group58_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w884, none, some w1472, none, some w13, none, none,
  none, some w2, none, some w1491, none, none, none, some w12, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w344,
  none, some w3433, none, some w667, none, none, none, none, none, some w1800, none, none,
  none, none, none, none, none, none, none, none, some w2908, none, none, some w19879,
  none, none, none, none, none, none, none, some w2914, none, none, none, none,
  none, none, none, none, none, none, some w2921, some w32790, none, none, none, none,
  none, none, none, none, none, some w2924, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w2072, some w291, some w14, some w448, some w2672, none,
  some w80, some w41, none, none, some w436, some w51, some w15, none, some w4351, some w2753, some w85, some w1132,
  none, none, none, some w134, none, some w3528, none, some w2499, some w16, some w1251, none, none,
  none, none, some w73, some w22, some w6117, none, some w1225, some w1131, none, none, none, none,
  none, some w400, some w10190, none, none, some w588, none, none, none, none, none, none,
  some w479, some w13038, none, none, none, none, none, none, none, none, none, some w662,
  some w13134, some w29732, none, none, none, none, none, none, none, none, some w711, some w13184,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  some w4117, some w149, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w9983, some w472, none, none, none, none,
  none, none, none, none, none, some w14556
]
private def group58_pathWords8 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690801745, 0, 581519517985, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 444690810130, 0, 0,
  0, 728121033490, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  0, 581516372260, 0, 728121021220, 0, 0, 0, 0, 0,
  444690809365, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983183190, 0, 0, 701238515830, 0, 0, 0,
  0, 0, 0, 0, 591149536615, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662299563640, 726456686200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701188368265,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 14049315105, 18630611505, 23211909921, 27793175585, 31763704097, 0,
  40926266145, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 0, 32373949714,
  36344773266, 40926266130, 45507563826, 0, 0, 0, 18630611475, 0, 27792655635,
  0, 36344768931, 40926265875, 45507563811, 0, 0, 0, 0, 23211909924,
  27793174820, 31760558372, 0, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373948949, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373940566, 36946846038, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41393722727, 45403542887, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43824273016,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 1450742321, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742324, 1737073444, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737040661
]⟩

private def group58_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095843959, group58_pathWords8, 3, [0, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group58_pathWords8.checked 17902095843959 = true from checked_of_cells (cells := group58_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w529, none, some w148, none, some w11, none, none,
  some w26, some w2, some w285, some w600, none, some w453, none, some w50, none, none, none, some w476,
  none, none, none, some w279, none, some w0, none, none, none, none, some w27, some w109,
  none, some w3434, none, some w580, none, none, none, none, none, some w2997, none, none,
  none, some w6580, none, none, none, none, none, none, some w3307, none, none, some w4208,
  none, none, none, none, none, none, none, some w3309, none, none, none, none,
  none, none, none, none, none, none, some w3321, some w411, none, none, none, none,
  none, none, none, none, none, some w3326, none, none, none, none, none, none,
  none, none, none, none, none, some w226, none, none, some w14, some w1249, none, none,
  none, some w41, none, none, none, none, some w15, some w1035, none, none, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w146, none, none, none, some w588, none, none, none, none, none, none,
  none, none, none, some w9376, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w5203, none, none,
  some w4117, some w149, none, none, none, some w1119, none, none, none, none, some w829, some w312,
  none, none, none, some w1760, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1787, none, none, none, some w4550, none, none,
  none, none, none, none, none, none, none, some w1738
]
private def group58_pathWords9 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690801985, 0, 581519448625, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 444690797650, 0, 581519358610,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 0, 0,
  581519354275, 0, 728121033235, 0, 0, 0, 0, 371390558740, 444690797140,
  0, 581517812500, 0, 728121025300, 0, 0, 0, 0, 0,
  444690797605, 0, 0, 0, 700417935205, 0, 0, 0, 0,
  0, 0, 517982995030, 0, 0, 700420626550, 0, 0, 0,
  0, 0, 0, 0, 591146526055, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662251394680, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700417664905,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 0, 0, 23211909921, 27793175105, 0, 0,
  0, 45507564577, 0, 0, 0, 0, 23211909906, 27793174850, 0,
  0, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793174821, 0, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 43776120950, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 696739137, 0, 0, 1450742321, 1737073441, 0,
  0, 0, 2844222753, 0, 0, 0, 0, 1450744370, 1737073426,
  0, 0, 0, 2844222786, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073445, 0, 0, 0, 2737407845, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2837648470
]⟩

private def group58_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095843999, group58_pathWords9, 2, [0, 1, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group58_pathWords9.checked 17902095843999 = true from checked_of_cells (cells := group58_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w989, none, some w1472, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, none, none, some w1113, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1804, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w213, some w291, some w14, some w448, some w1644, some w2754,
  some w80, some w41, none, none, some w17, some w51, some w15, some w1763, none, some w2977, some w85, some w204,
  none, none, none, some w134, none, none, none, some w324, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w10214, some w1554, some w2175, none, none, none, none,
  none, some w146, some w21, none, none, some w588, none, none, none, none, none, none,
  some w159, some w23, none, some w13185, none, none, none, none, none, none, none, some w200,
  some w35, some w2549, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  some w4117, some w149, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w9983, some w472, none, none, none, none,
  none, none, none, none, none, some w1787
]
private def group58_pathWords10 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690810145, 0, 581519517985, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 0, 728121024820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726406551160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 15729124641, 18630611505, 23211909921, 27793175585, 32373949729, 36344863281,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793175634, 0,
  36344969874, 40926266130, 45507564594, 0, 0, 0, 18630611475, 0, 0,
  0, 36344965539, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36344863284, 40926257460, 45507564084, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 43827501174, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45400409447, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 1450742321, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742324, 1737073444, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073445
]⟩

private def group58_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095844023, group58_pathWords10, 3, [0, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group58_pathWords10.checked 17902095844023 = true from checked_of_cells (cells := group58_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, none, some w464, none, none,
  some w26, some w2, none, some w600, none, some w453, none, some w50, none, none, none, some w476,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, some w6985,
  none, some w3434, none, some w580, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w4208,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, none, some w291, none, some w4576, none, none,
  none, some w1037, none, none, none, some w51, none, some w3274, none, none, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w82, none, none, none, some w920, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w15385, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w5203, none, some w786,
  none, some w149, none, none, none, some w1119, none, none, none, some w11051, none, some w312,
  none, none, none, some w1641, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w8396, none, none, none, some w3521,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1738
]
private def group58_pathWords11 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 444690797650, 0, 581519358610,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690801940,
  0, 581517812500, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700420626550, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 0, 18630611505, 0, 27793175121, 0, 0,
  0, 45507564081, 0, 0, 0, 18630613554, 0, 27793174866, 0,
  0, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793175060, 0, 0, 0, 45507564052, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 43777169526, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 696739137, 0, 1164413217, 0, 1737073441, 0,
  0, 0, 2844222753, 0, 0, 0, 1096186002, 0, 1737073426,
  0, 0, 0, 2844222738, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737040660, 0, 0, 0, 2844222740, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2837648470
]⟩

private def group58_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095844047, group58_pathWords11, 2, [0, 1, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group58_pathWords11.checked 17902095844047 = true from checked_of_cells (cells := group58_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, none, some w148, none, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w2832,
  none, some w3433, none, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w3444,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w291, some w14, some w4576, some w820, some w2754,
  some w79, some w41, none, none, some w436, some w51, some w15, some w3274, some w1413, some w2753, none, some w1132,
  none, none, none, some w134, none, some w3528, none, some w2499, some w16, some w176, none, none,
  none, none, some w73, some w22, some w6921, none, some w1225, some w1131, none, none, none, none,
  none, some w400, some w21, none, none, some w588, none, none, none, none, none, none,
  some w479, some w23, none, some w15385, none, none, none, none, none, none, none, some w662,
  some w35, some w8599, none, none, none, none, none, none, none, none, some w711, some w2506,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, some w149, none, none, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w10061
]
private def group58_pathWords12 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797860,
  0, 581516372260, 0, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700436355190, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611505, 23211909921, 27793175121, 31763634737, 36344863281,
  40926265905, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 27793174866, 32373937474,
  36344773266, 0, 45507563826, 0, 0, 0, 18630611475, 0, 27792655635,
  0, 36344768931, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373937444, 0, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 0, 43777169526, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41390589287, 43777272199, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 45402379896,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 1737073441, 0,
  0, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2735904886
]⟩

private def group58_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095844055, group58_pathWords12, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group58_pathWords12.checked 17902095844055 = true from checked_of_cells (cells := group58_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w100, none, some w148, none, some w11, none, none,
  some w26, some w2, some w285, some w477, none, some w453, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w0, none, none, none, none, some w27, none,
  none, some w2183, none, some w397, none, none, none, none, none, some w31, none, none,
  none, some w6580, none, none, none, none, none, none, some w34, none, none, some w3886,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w32788, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w25968, some w291, some w14, some w4777, some w281, some w1421,
  some w79, some w141, none, none, some w17, some w51, some w15, some w1035, some w851, none, some w124, some w142,
  none, none, none, some w134, some w6449, some w3152, some w1166, some w324, some w16, some w93, none, none,
  none, none, some w787, some w82, some w3060, some w1996, some w684, some w1276, none, none, none, none,
  none, some w26881, some w86, none, none, some w588, none, none, none, none, none, none,
  some w27341, some w90, none, some w9376, none, none, none, none, none, none, none, some w27905,
  some w113, some w29731, none, none, none, none, none, none, none, none, some w28288, some w1485,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, some w312,
  none, none, none, some w2207, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w11092, none, none, none, some w4550, none, none,
  none, none, none, none, none, none, none, some w25498
]
private def group58_pathWords13 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690813985, 0, 581519448625, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 444690813970, 0, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 581518922260, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700417935205, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 701490174070, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726454720120, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 14335644225, 18630611505, 23211909921, 27792655665, 32373953569, 36344932641,
  40926265905, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793174850, 32373953554,
  0, 40926265650, 45507564306, 0, 0, 0, 18630611475, 23211877395, 27792643155,
  31763540387, 36344965539, 40926265875, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 31763108372, 36344932644, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27792654645, 32373940549, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32365613910, 36946711638, 0, 43776120950, 0, 0,
  0, 0, 0, 0, 0, 36813485415, 41391572327, 45403420007, 0,
  0, 0, 0, 0, 0, 0, 0, 39259952760, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 1737073426,
  0, 0, 0, 2844222770, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737040181, 0, 0, 0, 2737407845, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2837713750
]⟩

private def group58_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095844127, group58_pathWords13, 3, [1, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 42
  validPaths := (show group58_pathWords13.checked 17902095844127 = true from checked_of_cells (cells := group58_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w1472, none, some w13, none, none,
  some w26, some w2, some w824, some w477, none, some w453, none, some w12, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, some w2183, none, some w397, none, none, none, none, none, some w31, none, none,
  none, some w3008, none, none, none, none, none, none, some w34, none, none, some w3886,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w32776, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w2072, some w18082, some w14, some w3153, some w2672, some w1421,
  some w80, some w141, none, none, some w950, some w51, some w15, some w1845, some w851, some w2977, some w85, some w142,
  none, none, none, some w134, some w6898, some w3152, some w1166, none, some w123, some w93, none, none,
  none, none, some w787, some w82, some w3060, none, some w684, some w1276, none, none, none, none,
  none, some w26879, some w86, none, none, some w588, none, none, none, none, none, none,
  some w27338, some w90, none, some w9384, none, none, none, none, none, none, none, some w27895,
  some w113, some w29712, none, none, none, none, none, none, none, none, some w28274, some w1485,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, some w9089, none, none,
  none, none, none, some w250, none, some w2437, none, none, none, none, none, none,
  none, some w1021, none, some w2207, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5790
]
private def group58_pathWords14 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 581519517985, 0,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 444690813970, 0, 581519358610,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 581518922260, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 701172909925, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 701490174070, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726407534200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 14049315105, 18075846945, 23211909921, 27792651585, 31763704097, 36344932641,
  40926266145, 45507564321, 0, 0, 13226113170, 18630613554, 23211909906, 27793175570, 32373953554,
  36344969874, 40926266130, 45507564306, 0, 0, 0, 18630611475, 23211876675, 27792643155,
  31763540387, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 31763108372, 0, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27792643125, 32373940549, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32365429590, 36946711638, 0, 43823306870, 0, 0,
  0, 0, 0, 0, 0, 36810536295, 41391572327, 45400470887, 0,
  0, 0, 0, 0, 0, 0, 0, 39212766840, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 696739121, 0, 0, 0, 0, 0,
  2271560481, 0, 2844222769, 0, 0, 0, 0, 0, 0,
  0, 2271560466, 0, 2844222770, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837665400
]⟩

private def group58_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095844143, group58_pathWords14, 3, [0, 1, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group58_pathWords14.checked 17902095844143 = true from checked_of_cells (cells := group58_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w100, none, some w1472, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1804, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w2072, some w18082, some w14, some w448, some w281, some w1421,
  some w80, some w141, none, none, some w17, some w51, some w15, some w373, none, some w2977, some w85, some w142,
  none, none, none, some w134, none, none, none, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w1996, some w162, some w365, none, none, none, none,
  none, some w87, some w21, none, none, some w588, none, none, none, none, none, none,
  some w96, some w23, none, some w3414, none, none, none, none, none, none, none, some w115,
  some w35, some w2549, none, none, none, none, none, none, none, none, some w140, some w1485,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, some w9089, none, some w786,
  none, none, none, none, none, some w2437, none, none, none, some w23503, none, none,
  none, none, none, some w2207, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3139
]
private def group58_pathWords15 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690813985, 0, 581519517985, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726406551160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 14049315105, 18075846945, 23211909921, 27793175585, 32373953569, 36344932641,
  40926266145, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 0,
  36344969874, 40926266130, 45507564306, 0, 0, 0, 18630611475, 0, 0,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36344932644, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43843229814, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45400409447, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 696739121, 0, 1164413217, 0, 0, 0,
  0, 0, 2844222769, 0, 0, 0, 1129740434, 0, 0,
  0, 0, 0, 2844222770, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844222772
]⟩

private def group58_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095844151, group58_pathWords15, 3, [0, 1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group58_pathWords15.checked 17902095844151 = true from checked_of_cells (cells := group58_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, some w477, none, some w453, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, some w344,
  none, some w2183, none, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w3886,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w691, some w291, some w14, some w3153, none, some w1421,
  none, some w141, none, none, some w436, some w51, some w15, some w3658, some w851, some w2753, some w124, some w142,
  none, none, none, some w134, none, some w3152, some w1166, some w2499, some w123, some w93, none, none,
  none, none, some w787, some w82, some w3060, none, some w684, some w1276, none, none, none, none,
  none, some w400, some w86, none, none, some w588, none, none, none, none, none, none,
  some w479, some w90, none, some w11579, none, none, none, none, none, none, none, some w662,
  some w113, some w838, none, none, none, none, none, none, none, none, some w711, some w2506,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w11051, none, some w312,
  none, none, none, some w1641, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17350, none, none, none, some w3521,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1738
]
private def group58_pathWords16 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 444690813970, 0, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 581518922260, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 701490174070, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 13581641025, 18630611505, 23211909921, 27792651585, 0, 36344932641,
  0, 45507564321, 0, 0, 15729124626, 18630613554, 23211909906, 27793175826, 32373953554,
  36344773266, 40926265650, 45507564306, 0, 0, 0, 18630611475, 0, 27792643155,
  31763540387, 36344768931, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 31763108372, 0, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 0, 43840084086, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 45402379896,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1096186002, 0, 1737073426,
  0, 0, 0, 2844222738, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1698337300, 0, 0, 0, 2844222740, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2837648470
]⟩

private def group58_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095844175, group58_pathWords16, 3, [1, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group58_pathWords16.checked 17902095844175 = true from checked_of_cells (cells := group58_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w1558, some w148, none, some w11, none, none,
  some w26, some w2, some w730, none, some w1117, some w453, none, some w50, none, none, none, none,
  some w1252, none, none, some w279, none, some w0, none, none, none, none, some w27, none,
  some w401, none, none, some w135, none, none, none, none, none, some w31, some w15605, some w4410,
  none, some w2775, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w4655, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w15, none, some w1312, some w1693, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w86, some w15228, none, some w1676, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w15229,
  none, some w838, none, none, none, none, none, none, none, none, none, some w114,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, none,
  some w5490, some w894, none, some w2963, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w8406, some w1686, none, some w6434, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2527, none, some w936, none, none, none, none, none, none,
  none, none, none, some w4555
]
private def group58_pathWords17 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 517983061345, 581519448625, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 361154255410, 0, 517983003970, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 361337686435, 0, 0,
  581519354275, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 517983060325, 581451813445, 0, 700776407365, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700454283655, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 23211909906, 0, 31763544722,
  36946666818, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373940549, 36946723173, 0, 45507547717, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946723175, 0, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 0,
  2023371074, 2271559986, 0, 2844221746, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2022846789, 2309169477, 0, 2844221765, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309169511, 0, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837649016
]⟩

private def group58_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095844895, group58_pathWords17, 2, [1, 4, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group58_pathWords17.checked 17902095844895 = true from checked_of_cells (cells := group58_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w1472, none, some w13, none, none,
  some w26, some w2, some w824, none, some w3562, some w453, none, some w12, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  some w401, none, none, some w135, none, none, none, none, none, some w31, none, some w31358,
  none, some w2775, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w32573, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w2072, some w291, some w14, none, some w2672, none,
  some w80, some w449, none, none, some w950, some w6889, some w15, some w1845, some w1312, some w6484, some w85, some w88,
  none, none, none, some w134, some w2666, none, some w27339, none, some w123, some w93, none, none,
  none, none, some w787, some w82, some w4153, some w27718, none, some w4382, none, none, none, none,
  none, some w992, some w86, none, some w4806, some w5052, none, none, none, none, none, none,
  some w1022, some w90, none, some w9384, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w29722,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w6399, some w1021, none, some w2963, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2527, none, some w25483, none, none, none, none, none, none,
  none, none, none, some w4555
]
private def group58_pathWords18 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 581519517985, 0,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 0, 517983196690, 581519358610,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 581450703685, 0, 700776407365, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 701243664775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 14049315105, 18630611505, 23211909921, 0, 31763704097, 0,
  40926266145, 45507564593, 0, 0, 13226113170, 18162939410, 23211909906, 27793175570, 31763544722,
  36946859538, 40926266130, 45507564562, 0, 0, 0, 18630611475, 22572140835, 0,
  32365438275, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 32365549140, 36340668980, 0, 43798525460, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 0, 40925995845, 45507547973, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 0, 43823306870, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 45402560120,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2023371794, 2271560466, 0, 2844221746, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309169511, 0, 2837660007,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837649016
]⟩

private def group58_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095844911, group58_pathWords18, 3, [1, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group58_pathWords18.checked 17902095844911 = true from checked_of_cells (cells := group58_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, some w730, none, none, some w453, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, some w344,
  some w401, none, none, some w4209, none, none, none, none, none, some w31, none, none,
  none, some w2775, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w691, some w291, some w14, none, none, none,
  none, some w6518, none, none, some w436, some w1540, some w15, none, some w1312, some w2753, some w124, some w88,
  none, none, none, some w134, some w2666, none, some w1166, some w2499, some w123, some w93, none, none,
  none, none, some w787, some w82, some w895, some w1109, none, some w4382, none, none, none, none,
  none, some w400, some w86, none, none, some w11578, none, none, none, none, none, none,
  some w479, some w90, none, none, none, none, none, none, none, none, none, some w662,
  some w113, some w838, none, none, none, none, none, none, none, none, some w711, some w2506,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17250, some w829, none,
  none, none, none, some w1641, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6389, none, none, none, none, some w3521,
  none, none, none, none, none, none, none, none, none, some w6434
]
private def group58_pathWords19 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 361154255410, 0, 0, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  517983049300, 0, 0, 700776408340, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700776407365, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 13581641025, 18630611505, 23211909921, 0, 0, 0,
  0, 43798525521, 0, 0, 15729124626, 17556871730, 23211909906, 0, 31763544722,
  36344773266, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22572140835, 0,
  31763540387, 36344768931, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 32373940564, 36946712148, 0, 43798525460, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 0, 0, 43798525461, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 45402379896,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1159100562, 1450744370, 0,
  0, 0, 0, 2844222738, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742292, 0, 0, 0, 0, 2844222740, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844221765
]⟩

private def group58_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095844943, group58_pathWords19, 3, [1, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group58_pathWords19.checked 17902095844943 = true from checked_of_cells (cells := group58_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, some w884, some w1558, some w148, none, some w11, none, none,
  some w11632, some w2, none, some w661, some w1117, none, none, none, none, none, none, some w1026,
  some w1252, none, none, some w31367, none, some w0, none, none, none, none, some w7, some w344,
  some w401, some w3433, none, some w667, none, none, none, none, none, some w4, none, some w4410,
  none, some w1177, none, none, none, none, none, none, some w11700, none, none, some w3444,
  none, none, none, none, none, none, none, some w13386, none, some w4655, none, none,
  none, none, none, none, none, none, some w13426, none, none, none, none, none,
  none, none, none, none, none, some w13454, none, none, none, none, none, none,
  none, none, none, none, none, some w971, none, some w291, some w14, none, some w820, some w2123,
  some w79, some w41, none, none, some w436, some w51, some w15, none, some w1413, some w1693, none, some w1132,
  none, none, none, some w134, some w6893, some w3528, some w7352, some w2499, some w16, some w1251, none, none,
  none, none, some w73, some w22, some w6117, some w8530, some w1225, some w1131, none, none, none, none,
  none, some w400, some w21, none, some w1709, some w11578, none, none, none, none, none, none,
  some w479, some w13035, none, none, none, none, none, none, none, none, none, some w662,
  some w15332, some w8599, none, none, none, none, none, none, none, none, some w711, some w15395,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, none, none, some w3383,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w25108
]
private def group58_pathWords20 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 444690801745, 517983061345, 581519448625, 0,
  728121033265, 0, 0, 251665978690, 298089816850, 0, 444690797890, 517983003970, 0,
  0, 0, 0, 0, 0, 283826948515, 361337686435, 0, 0,
  581453490595, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  517983049300, 581516372260, 0, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 581451813445, 0, 728120767045, 0, 0, 0, 0,
  0, 0, 517983061270, 0, 0, 700436355190, 0, 0, 0,
  0, 0, 0, 0, 591147585895, 0, 700454283655, 0, 0,
  0, 0, 0, 0, 0, 0, 662268352120, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700688983945,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 0, 18630611505, 23211909921, 0, 31763634737, 36946724193,
  40926265905, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 0, 32373937474,
  36946666818, 0, 45507563826, 0, 0, 0, 18630611475, 22592124435, 27792655635,
  32365630995, 36344768931, 40926265875, 45507563811, 0, 0, 0, 0, 23211909924,
  27793174820, 31760558372, 36340738340, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 0, 40925999685, 43798525461, 0, 0, 0,
  0, 0, 0, 32373940566, 36946724118, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391772007, 43777272199, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43793061496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 0, 0, 2844221732, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2737066343
]⟩

private def group58_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095844951, group58_pathWords20, 3, [3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 40
  validPaths := (show group58_pathWords20.checked 17902095844951 = true from checked_of_cells (cells := group58_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, none, some w464, none, none,
  some w26, some w2, some w730, some w600, none, some w453, none, some w50, none, none, none, some w5055,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, some w109,
  some w8039, some w3434, none, some w580, none, none, none, none, none, some w31, none, none,
  none, some w2775, none, none, none, none, none, none, some w6993, none, none, some w4208,
  none, none, none, none, none, none, none, some w7001, none, none, none, none,
  none, none, none, none, none, none, some w7009, some w411, none, none, none, none,
  none, none, none, none, none, some w7016, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w291, some w14, none, some w1572, some w2754,
  none, some w1037, none, none, some w950, some w1540, some w15, none, some w1270, none, some w124, some w88,
  none, none, none, some w134, some w2666, some w3976, some w1166, none, some w123, some w176, none, none,
  none, none, some w787, some w82, some w6914, some w8553, some w1116, some w920, none, none, none, none,
  none, some w146, some w86, some w12984, none, some w4387, none, none, none, none, none, none,
  some w159, some w6931, none, none, none, none, none, none, none, none, none, some w200,
  some w6945, some w838, none, none, none, none, none, none, none, none, some w234, some w6960,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3379, none, some w10081,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4555
]
private def group58_pathWords21 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 361154255410, 444690797650, 0, 581519358610,
  0, 728121033010, 0, 0, 0, 296913176995, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  517983065620, 581517812500, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700776407365, 0, 0, 0, 0,
  0, 0, 517983065110, 0, 0, 700420626550, 0, 0, 0,
  0, 0, 0, 0, 591147647335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662269335160, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700704712585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611505, 23211909921, 0, 32373941569, 36344863281,
  0, 45507564081, 0, 0, 13226113170, 17556871730, 23211909906, 0, 32373937234,
  0, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22572140835, 27792659475,
  31763540387, 0, 40926265635, 45507564051, 0, 0, 0, 0, 23211877140,
  27793175060, 31761998612, 36946728468, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 36340738341, 0, 45507547941, 0, 0, 0,
  0, 0, 0, 32373936726, 36946727958, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41391833447, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43794044536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271552276, 0, 2837648980, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837649016
]⟩

private def group58_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095845007, group58_pathWords21, 3, [3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group58_pathWords21.checked 17902095845007 = true from checked_of_cells (cells := group58_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, none, some w1558, some w148, none, some w11, none, none,
  none, some w2, none, none, some w1117, none, none, none, none, none, none, some w5055,
  some w1252, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w7463, some w31364, none, some w8761, none, none, none, none, none, some w4, none, some w4410,
  none, some w1177, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w4655, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w213, some w291, some w14, none, none, none,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w134, some w6893, none, none, none, none, some w176, none, none,
  none, none, some w73, none, none, none, none, some w1506, none, none, none, none,
  none, none, none, none, none, some w4387, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23452, some w786,
  some w4117, none, none, none, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17238, some w11074, none, none, none,
  none, some w17880, none, none, none, none, some w9103, none, none, none, none, some w3383,
  none, none, none, none, none, none, none, none, none, some w7839
]
private def group58_pathWords22 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 0, 517983061345, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  0, 0, 0, 0, 0, 296913176995, 361337686435, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517983003940, 581451813460, 0, 728120767060, 0, 0, 0, 0, 0,
  444690797125, 0, 581451813445, 0, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700454283655, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124641, 18630611505, 23211909921, 0, 0, 0,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 22592124435, 0,
  0, 0, 0, 45507564051, 0, 0, 0, 0, 23211909924,
  0, 0, 0, 0, 45507547940, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 45507547941, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 982664545, 1164413217, 1450742321, 0, 0,
  0, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1117287955, 1450742291,
  0, 0, 0, 0, 2837730835, 0, 0, 0, 0,
  1444129060, 0, 0, 0, 0, 2844221732, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844221733
]⟩

private def group58_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095845015, group58_pathWords22, 2, [0, 2, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group58_pathWords22.checked 17902095845015 = true from checked_of_cells (cells := group58_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, some w730, some w477, none, some w453, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  some w401, some w2183, none, some w397, none, none, none, none, none, some w31, none, none,
  none, some w2775, none, none, none, none, none, none, some w34, none, none, some w3886,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w9502, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, some w3153, none, some w1421,
  none, some w141, none, none, some w11252, some w1540, some w15, none, some w851, none, some w124, some w142,
  none, none, none, some w134, some w2666, some w3152, some w1166, none, some w123, some w93, none, none,
  none, none, some w787, some w82, some w3060, some w1109, some w684, some w1276, none, none, none, none,
  none, some w992, some w86, some w9286, none, some w4186, none, none, none, none, none, none,
  some w9268, some w90, none, none, none, none, none, none, none, none, none, some w9301,
  some w113, some w9392, none, none, none, none, none, none, none, none, some w9334, some w1485,
  none, none, none, none, none, none, none, none, none, some w6519, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w11054, some w829, none,
  none, none, none, some w2963, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6389, none, none, none, none, some w17877,
  none, none, none, none, none, none, none, none, none, some w7302
]
private def group58_pathWords23 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 361154255410, 444690813970, 0, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 581518922260, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700776407365, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 701490174070, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726442186360, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 27792651585, 0, 36344932641,
  0, 45507564321, 0, 0, 14295660690, 17556871730, 23211909906, 0, 32373953554,
  0, 40926265650, 45507564306, 0, 0, 0, 18630611475, 22572140835, 27792643155,
  31763540387, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 31763108372, 36946712148, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36340668981, 0, 45507547701, 0, 0, 0,
  0, 0, 0, 32365564950, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36812702055, 41391572327, 45402636647, 0,
  0, 0, 0, 0, 0, 0, 0, 39247419000, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843151753, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1163999890, 1450744370, 0,
  0, 0, 0, 2844221746, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742292, 0, 0, 0, 0, 2837665300, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844221749
]⟩

private def group58_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095845135, group58_pathWords23, 3, [1, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group58_pathWords23.checked 17902095845135 = true from checked_of_cells (cells := group58_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, some w100, some w1558, some w148, none, some w11, none, none,
  none, some w2, none, none, some w1117, none, none, some w7025, none, none, none, none,
  some w1252, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w6994, some w31359, none, some w67, none, none, none, none, none, some w4, none, some w4410,
  none, some w1177, none, none, none, none, none, none, some w6556, none, none, none,
  none, none, none, none, none, none, none, some w7473, none, some w4655, none, none,
  none, none, none, none, none, none, some w7496, some w32792, none, none, none, none,
  none, none, none, none, none, some w7501, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, none, none, some w281, some w1421,
  none, some w141, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w27144, some w9320, none, some w1506, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w27906,
  none, some w29734, none, none, none, none, none, none, none, none, none, some w10332,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, some w14576, some w2067, none, some w2437, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, some w1476, none, some w3383,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2527, none, some w14768, none, none, none, none, none, none,
  none, none, none, some w4555
]
private def group58_pathWords24 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 444690813985, 517983061345, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  0, 728120767810, 0, 0, 0, 0, 361337686435, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983265060, 581450703700, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 581451813445, 0, 728120767045, 0, 0, 0, 0,
  0, 0, 517983257110, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591150719335, 0, 700454283655, 0, 0,
  0, 0, 0, 0, 0, 0, 662318487160, 726458898040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701491144585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 0, 0, 32373953569, 36344932641,
  0, 45507564321, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 31694889812, 36946927908, 0, 45507547940, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36813746535, 0, 45403681127, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43843196536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 1985194273,
  2309182497, 0, 2844222769, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 2271555876, 0, 2844221732, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309169511, 0, 2740199783,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837649016
]⟩

private def group58_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095845143, group58_pathWords24, 2, [0, 3, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group58_pathWords24.checked 17902095845143 = true from checked_of_cells (cells := group58_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w634, some w148, none, some w11, none, none,
  some w26, some w2, some w285, none, some w793, some w453, none, some w50, none, none, none, none,
  some w609, none, none, some w279, none, some w0, none, none, none, none, some w27, none,
  some w72, none, none, some w135, none, none, none, none, none, some w31, some w6991, some w5074,
  none, some w800, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w6581, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w15, none, some w1312, some w1273, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w86, some w9312, none, some w1359, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7926,
  none, some w838, none, none, none, none, none, none, none, none, none, some w114,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, none,
  some w5490, some w894, none, some w1760, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w8406, some w1686, none, some w1896, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230, none, some w936, none, none, none, none, none, none,
  none, none, none, some w25051
]
private def group58_pathWords25 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983069505, 581519448625, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 517982995810, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0,
  581519354275, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 517982995045, 581474857285, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700420860295, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 23211909906, 0, 31763544722,
  36946658658, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373940549, 36946657893, 0, 45507551557, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946657895, 0, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 0,
  2023371074, 2271559986, 0, 2844222786, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2022846789, 2309169477, 0, 2844222021, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671, 0, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736006776
]⟩

private def group58_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095845919, group58_pathWords25, 2, [1, 4, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group58_pathWords25.checked 17902095845919 = true from checked_of_cells (cells := group58_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w431, some w1472, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w135, none, none, none, none, none, some w4, none, none,
  none, some w154, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1804, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w2072, some w1501, some w14, some w448, some w2672, some w1286,
  some w80, some w41, none, none, some w17, some w51, some w15, none, some w1387, some w2977, some w85, some w204,
  none, none, none, some w134, some w319, none, none, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w266, none, some w1196, none, none, none, none,
  none, some w87, some w21, some w11407, some w1182, some w2128, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w2549, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  some w4117, none, none, none, none, some w1815, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w9983, none, none, none, none, some w2875,
  none, none, none, none, none, none, none, none, none, some w1896
]
private def group58_pathWords26 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 517983196705, 581519517985, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726406551160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 14049315105, 18162939425, 23211909921, 27793175585, 31763704097, 36946859553,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373949794,
  36344969874, 40926266130, 45507564594, 0, 0, 0, 18630611475, 22588918179, 0,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 0, 45507551540, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36342178629, 40926057285, 45507552069, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45400409447, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 1450742321, 0, 0,
  0, 0, 2844222001, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742324, 0, 0, 0, 0, 2844222004, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222021
]⟩

private def group58_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095845943, group58_pathWords26, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group58_pathWords26.checked 17902095845943 = true from checked_of_cells (cells := group58_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, none, some w464, none, none,
  some w26, some w2, some w698, none, some w793, some w453, none, some w50, none, none, none, some w1360,
  some w609, none, none, some w279, none, some w56, none, none, none, none, some w27, some w344,
  some w4026, some w31381, none, some w4209, none, none, none, none, none, some w31, none, some w5074,
  none, some w800, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w6581, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w436, none, some w15, none, none, some w1273, none, some w88,
  none, none, none, none, some w2073, none, none, some w2499, none, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w15172, none, some w2304, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2506,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w11039, none, some w829, none,
  none, some w894, none, some w1641, none, none, none, none, some w11074, none, none, some w24362,
  none, some w2115, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1686, none, some w6086, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3962
]
private def group58_pathWords27 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 581519358610,
  0, 728121033010, 0, 0, 0, 296661518755, 361086028195, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  517983069460, 581474857300, 0, 700776408340, 0, 0, 0, 0, 0,
  444690800965, 0, 581474857285, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700420860295, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15729124626, 0, 23211909906, 0, 0,
  36946658658, 0, 45507564562, 0, 0, 0, 0, 21783611811, 0,
  0, 36344768931, 0, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 36342178581, 0, 45507552021, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45402379896,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 827750546, 0, 1450744370, 0,
  0, 2271559986, 0, 2844222738, 0, 0, 0, 0, 1450742291,
  0, 0, 2300990483, 0, 2844221971, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309169477, 0, 2844221973, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736871032
]⟩

private def group58_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095845967, group58_pathWords27, 2, [1, 2, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group58_pathWords27.checked 17902095845967 = true from checked_of_cells (cells := group58_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w65, some w3862, some w3, none, some w529, some w634, none, none, some w464, none, none,
  some w26, some w2, some w698, some w600, some w793, some w453, none, some w50, none, none, none, some w476,
  some w609, none, none, some w279, none, some w3890, none, none, none, none, some w27, some w109,
  some w72, some w3434, none, some w580, none, none, none, none, none, some w31, none, some w5074,
  none, some w800, none, none, none, none, none, none, some w4642, none, none, some w4208,
  none, none, none, none, none, none, none, some w5081, none, some w6581, none, none,
  none, none, none, none, none, none, some w5085, some w411, none, none, none, none,
  none, none, none, none, none, some w5091, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w291, some w14, none, some w1572, some w2754,
  none, some w1037, none, none, some w950, some w51, some w15, none, some w1270, some w1273, some w124, some w88,
  none, none, none, some w134, none, some w3976, some w7353, none, some w4368, some w176, none, none,
  none, none, some w787, some w82, some w6914, some w8531, some w1116, some w920, none, none, none, none,
  none, some w146, some w86, none, some w1288, some w1359, none, none, none, none, none, none,
  some w159, some w5837, none, none, none, none, none, none, none, none, none, some w200,
  some w7407, some w838, none, none, none, none, none, none, none, none, some w234, some w6513,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1966, some w1581, none, none, none, none, none, none, none, none,
  none, some w12651
]
private def group58_pathWords28 : PathTable 10 := ⟨#[
  0, 153168078145, 251665982785, 298089816865, 0, 444690801985, 517983069505, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 361107130210, 444690797650, 517982995810, 581519358610,
  0, 728121033010, 0, 0, 0, 279800416675, 361086028195, 0, 0,
  581519354275, 0, 728120841235, 0, 0, 0, 0, 371390558740, 444690797140,
  517982987860, 581517812500, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 581474857285, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517982995750, 0, 0, 700420626550, 0, 0, 0,
  0, 0, 0, 0, 591146537575, 0, 700420860295, 0, 0,
  0, 0, 0, 0, 0, 0, 662251579000, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420614025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611505, 23211909921, 0, 32373941569, 36344863281,
  0, 45507564081, 0, 0, 13226113170, 18630613554, 23211909906, 0, 32373937234,
  36946658658, 40926265650, 45507564562, 0, 0, 0, 18630611475, 0, 27792659475,
  32365761555, 0, 40926073875, 45507564051, 0, 0, 0, 0, 23211877140,
  27793175060, 31761998612, 36342178580, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 40926064965, 45507551557, 0, 0, 0,
  0, 0, 0, 32373936726, 36946658598, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390723687, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43776288376,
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
  0, 0, 0, 0, 0, 0, 0, 0, 2586912376,
  2735887992, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736018985
]⟩

private def group58_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095846031, group58_pathWords28, 3, [7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group58_pathWords28.checked 17902095846031 = true from checked_of_cells (cells := group58_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w2905, none, some w3, none, none, some w634, some w31382, none, some w3205, none, none,
  some w26, some w2, some w698, some w477, some w793, some w453, none, some w50, none, none, none, none,
  some w609, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  some w2909, some w2183, none, some w397, none, none, none, none, none, some w31, none, some w5074,
  none, some w800, none, none, none, none, none, none, some w2772, none, none, some w3886,
  none, none, none, none, none, none, none, some w2915, none, some w6581, none, none,
  none, none, none, none, none, none, some w2922, some w411, none, none, none, none,
  none, none, none, none, none, some w2925, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w851, some w1273, none, some w142,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w904,
  none, some w838, none, none, none, none, none, none, none, none, none, some w3685,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w11115, some w3514, none, some w2207, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230, none, some w12671, none, none, none, none, none, none,
  none, none, none, some w5790
]
private def group58_pathWords29 : PathTable 10 := ⟨#[
  0, 165232129345, 0, 298089816865, 0, 0, 517983069505, 581474858305, 0,
  728120833345, 0, 0, 251665994770, 298089816850, 361107130210, 444690813970, 517982995810, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983265300, 581518922260, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 581474857285, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983256870, 0, 0, 701490174070, 0, 0, 0,
  0, 0, 0, 0, 591150715495, 0, 700420860295, 0, 0,
  0, 0, 0, 0, 0, 0, 662318425720, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701490161545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 32373953554,
  36946658658, 0, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 0, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43843135096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2023372130, 2309182482, 0, 2844222770, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671, 0, 2740195943,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837665400
]⟩

private def group58_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095846159, group58_pathWords29, 2, [1, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group58_pathWords29.checked 17902095846159 = true from checked_of_cells (cells := group58_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, none, some w464, none, none,
  some w26, some w2, some w730, none, some w793, some w453, none, some w50, none, none, none, none,
  some w609, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  some w401, none, none, some w135, none, none, none, none, none, some w31, some w9441, some w5074,
  none, some w800, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w6581, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w15, none, some w1312, some w1273, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w86, some w9316, none, some w1359, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w904,
  none, some w838, none, none, none, none, none, none, none, none, none, some w114,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, none,
  some w14606, some w894, none, some w2963, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w8406, some w1686, none, some w6434, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2527, none, some w936, none, none, none, none, none, none,
  none, none, none, some w4555
]
private def group58_pathWords30 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 361154255410, 0, 517982995810, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 517983068485, 581474857285, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700420860295, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 23211909906, 0, 31763544722,
  36946658658, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373940549, 36946731333, 0, 45507551557, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 0, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 0,
  2023371106, 2271559986, 0, 2844221746, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2022846789, 2309169477, 0, 2844221765, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309169511, 0, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837649016
]⟩

private def group58_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095846927, group58_pathWords30, 2, [1, 4, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group58_pathWords30.checked 17902095846927 = true from checked_of_cells (cells := group58_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w1558, some w148, none, some w11, none, none,
  none, some w2, none, none, some w1117, none, none, none, none, none, none, none,
  some w1252, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w401, none, none, some w135, none, none, none, none, none, some w4, some w3561, some w4410,
  none, some w1177, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w4655, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w14, none, some w820, some w2123,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, some w1693, none, none,
  none, none, none, some w134, some w6893, none, some w7352, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, some w3985, some w8530, none, some w1506, none, none, none, none,
  none, some w87, some w21, some w4794, some w1709, some w1676, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w4117, none, some w10008, some w751, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1139, some w631, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2527
]
private def group58_pathWords31 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983061345, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  0, 0, 0, 0, 0, 0, 361337686435, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 517983003205, 581451813445, 0, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700454283655, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23211909921, 0, 31763634737, 36946724193,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36946666818, 0, 0, 0, 0, 0, 18630611475, 22592124435, 0,
  32365630995, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373937700, 36340738340, 0, 45507547940, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946666053, 40925999685, 45507547717, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450742321, 0, 2023371361,
  2271560241, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333, 2309165637, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309169511
]⟩

private def group58_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095846935, group58_pathWords31, 3, [0, 4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group58_pathWords31.checked 17902095846935 = true from checked_of_cells (cells := group58_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w59, some w148, none, some w11, none, none,
  some w26, some w2, some w285, none, some w422, some w453, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w0, none, none, none, none, some w27, none,
  none, none, none, some w135, none, none, none, none, none, some w31, none, some w2310,
  none, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w2926, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, some w1249, some w4345, some w188,
  some w79, some w41, none, none, some w17, some w51, some w15, some w1035, some w254, some w607, some w124, some w88,
  none, none, none, some w134, some w6449, none, some w2889, some w324, some w16, some w93, none, none,
  none, none, some w787, some w82, some w1643, some w2676, none, some w546, none, none, none, none,
  none, some w992, some w86, some w1872, some w564, some w1274, none, none, none, none, none, none,
  some w1022, some w90, none, some w9376, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w19214,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24360, none, some w25499, none, none, none, none, none, none,
  none, none, none, some w2961
]
private def group58_pathWords32 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 517983327265, 581519448625, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 517983327250, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 581492613445, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 701778438535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 27793175105, 32365631025, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793174850, 32373957954,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 18630611475, 23211877395, 0,
  32365430115, 36344965539, 40926265875, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 32365426260, 36343288340, 0, 45507555860, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36343288389, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 0, 43776120950, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 45403420280,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2300842855, 0, 2837713767,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837526136
]⟩

private def group58_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095847967, group58_pathWords32, 3, [6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group58_pathWords32.checked 17902095847967 = true from checked_of_cells (cells := group58_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w1472, none, some w13, none, none,
  some w26, some w2, some w824, none, some w422, some w453, none, some w12, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, none, none, some w135, none, none, none, none, none, some w31, none, some w2310,
  none, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w2926, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w2072, some w291, some w14, none, some w2672, none,
  some w80, some w449, none, none, some w950, some w51, some w15, some w1845, some w1312, some w607, some w85, some w8643,
  none, none, none, some w134, some w6898, none, some w2889, none, some w123, some w93, none, none,
  none, none, some w787, some w82, some w1643, some w2676, none, some w546, none, none, none, none,
  none, some w992, some w86, none, some w564, some w1274, none, none, none, none, none, none,
  some w1022, some w90, none, some w9384, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w29713,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w6399, some w1021, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24352, none, some w25474, none, none, none, none, none, none,
  none, none, none, some w2961
]
private def group58_pathWords33 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 581519517985, 0,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 0, 517983327250, 581519358610,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 581492613445, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 701778438535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 14049315105, 18630611505, 23211909921, 0, 31763704097, 0,
  40926266145, 45507564593, 0, 0, 13226113170, 18630613554, 23211909906, 27793175570, 31763544722,
  36946990098, 40926266130, 45507556370, 0, 0, 0, 18630611475, 23211876675, 0,
  32365430115, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 32365426260, 36343288340, 0, 45507555860, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 0, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 0, 43823306870, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 45400471160,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2023371794, 2271560466, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2300658535, 0, 2837529447,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837526136
]⟩

private def group58_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095847983, group58_pathWords33, 3, [1, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group58_pathWords33.checked 17902095847983 = true from checked_of_cells (cells := group58_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w59, some w1472, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1804, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w2072, some w291, some w14, some w448, some w2672, some w188,
  some w80, some w3073, none, none, some w17, some w51, some w15, none, some w254, some w2977, some w85, some w204,
  none, none, none, some w134, none, none, none, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1643, none, none, some w165, none, none, none, none,
  none, some w87, some w21, some w1872, some w160, some w475, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w2549, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w14481,
  some w4117, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w9983, none, none, none, none, some w1051,
  none, none, none, none, none, none, none, none, none, some w4131
]
private def group58_pathWords34 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 517983327265, 581519517985, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726406551160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 14049315105, 18630611505, 23211909921, 27793175585, 31763704097, 36946990113,
  40926266145, 45507556385, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  36344969874, 40926266130, 45507564594, 0, 0, 0, 18630611475, 0, 0,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32365426260, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36343288389, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45400409447, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1130858785, 1450742321, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742324, 0, 0, 0, 0, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222277
]⟩

private def group58_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095847991, group58_pathWords34, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group58_pathWords34.checked 17902095847991 = true from checked_of_cells (cells := group58_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, none, some w422, some w453, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, some w344,
  none, some w15633, none, some w4209, none, none, none, none, none, some w31, none, some w2310,
  none, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w2926, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w691, some w291, some w14, none, some w3063, none,
  none, some w6518, none, none, some w436, some w51, some w15, none, some w3836, some w607, some w124, some w88,
  none, none, none, some w134, some w2882, none, some w2889, some w2499, some w123, some w93, none, none,
  none, none, some w787, some w82, some w15109, some w2676, some w18895, some w546, none, none, none, none,
  none, some w400, some w86, some w11409, some w564, some w2766, none, none, none, none, none, none,
  some w479, some w90, none, none, none, none, none, none, none, none, none, some w662,
  some w113, some w838, none, none, none, none, none, none, none, none, some w711, some w2506,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14475, none, none,
  none, some w14666, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17543, none, some w4762,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2961
]
private def group58_pathWords35 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 0, 517983327250, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 581492613460, 0, 700776408340, 0, 0, 0, 0, 0,
  444690800965, 0, 581492613445, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 701778438535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 13581641025, 18630611505, 23211909921, 0, 32365569345, 0,
  0, 43798525521, 0, 0, 15729124626, 18630613554, 23211909906, 0, 32373957906,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22568077155, 0,
  32365430115, 36344768931, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 32365569300, 36343288340, 40926126420, 45507555860, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36343288341, 40926126405, 45507555861, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 45402379896,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1094088850, 0, 0,
  0, 2309186834, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2300798228, 0, 2844222228, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837526136
]⟩

private def group58_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095848015, group58_pathWords35, 3, [1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group58_pathWords35.checked 17902095848015 = true from checked_of_cells (cells := group58_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, some w59, some w148, none, some w11, none, none,
  none, some w2, none, some w661, none, none, none, some w2929, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w344,
  some w2910, some w3433, none, some w667, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w3444,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w19923, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w18043, some w291, some w14, none, some w4345, some w188,
  some w79, some w41, none, none, some w436, some w51, some w15, none, some w3836, some w2753, some w7943, some w1132,
  none, none, none, some w134, none, some w3528, none, some w2499, some w16, some w1251, none, none,
  none, none, some w73, some w22, some w6117, some w6933, some w1225, some w165, none, none, none, none,
  none, some w400, some w21, some w11409, some w160, some w2766, none, none, none, none, none, none,
  some w18480, some w23, none, none, none, none, none, none, none, none, none, some w18667,
  some w35, some w19215, none, none, none, none, none, none, none, none, some w18803, some w2506,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1051
]
private def group58_pathWords36 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 517983327265, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 728120890690, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  517983326500, 581516372260, 0, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700436355190, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726458775160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 14621942865, 18630611505, 23211909921, 0, 32365631025, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 0, 32373957906,
  36344773266, 40926123330, 45507563826, 0, 0, 0, 18630611475, 0, 27792655635,
  0, 36344768931, 40926265875, 45507563811, 0, 0, 0, 0, 23211909924,
  27793174820, 31760558372, 36946989348, 40926253860, 45507555620, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 36343288341, 40926122565, 45507555861, 0, 0, 0,
  0, 0, 0, 32365629750, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36813738855, 41390589287, 45403673447, 0,
  0, 0, 0, 0, 0, 0, 0, 39264007800, 45402379896,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844222244
]⟩

private def group58_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095848023, group58_pathWords36, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group58_pathWords36.checked 17902095848023 = true from checked_of_cells (cells := group58_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, some w31395, none, some w3333, none, none,
  some w26, some w2, none, some w600, some w422, some w453, none, some w50, none, none, none, some w476,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, some w109,
  some w2692, some w3434, none, some w580, none, none, none, none, none, some w31, none, some w2310,
  none, some w374, none, none, none, none, none, none, some w34, none, none, some w4208,
  none, none, none, none, none, none, none, some w39, none, some w2926, none, none,
  none, none, none, none, none, none, some w47, some w32798, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w291, some w14, none, some w1673, some w2754,
  some w6150, some w1037, none, none, some w950, some w51, some w15, none, some w1270, some w607, some w124, some w88,
  none, none, none, some w134, some w2882, some w3976, some w2889, none, some w123, some w176, none, none,
  none, none, some w787, some w82, some w27343, some w3996, some w1116, some w546, none, none, none, none,
  none, some w146, some w86, none, some w564, some w897, none, none, none, none, none, none,
  some w27342, some w90, none, none, none, none, none, none, none, none, none, some w27909,
  some w113, some w29739, none, none, none, none, none, none, none, none, some w28294, some w114,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w17475, some w894, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7271, none, some w936, none, none, none, none, none, none,
  none, none, none, some w2961
]
private def group58_pathWords37 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 581492614465, 0,
  728120894785, 0, 0, 251665994770, 298089816850, 0, 444690797650, 517983327250, 581519358610,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  517983326740, 581517812500, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 581492613445, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700420626550, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 701778438535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726474503800, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611505, 23211909921, 0, 32373957921, 36344863281,
  40926127425, 45507564081, 0, 0, 13226113170, 18630613554, 23211909906, 0, 32373937234,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22568077155, 27792659475,
  32365430115, 0, 40926265635, 45507564051, 0, 0, 0, 0, 23211877140,
  27793175060, 32365699860, 36946989588, 40926257940, 45507555860, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 40926126405, 45507555621, 0, 0, 0,
  0, 0, 0, 32365691190, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36814721895, 41391572327, 45404656487, 0,
  0, 0, 0, 0, 0, 0, 0, 39279736440, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2023372370, 2271559986, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309170535, 0, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837526136
]⟩

private def group58_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095848079, group58_pathWords37, 3, [1, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 42
  validPaths := (show group58_pathWords37.checked 17902095848079 = true from checked_of_cells (cells := group58_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, some w477, some w422, some w453, none, some w2472, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, some w2183, none, some w397, none, none, none, none, none, some w31, none, some w2310,
  none, some w374, none, none, none, none, none, none, some w34, none, none, some w3886,
  none, none, none, none, none, none, none, some w39, none, some w2926, none, none,
  none, none, none, none, none, none, some w47, some w11766, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w9197, some w691, some w8472, some w14, some w3153, some w3063, some w1421,
  none, some w141, none, none, some w950, some w51, some w15, none, some w851, some w607, some w3410, some w142,
  none, none, none, some w134, some w2882, some w3152, some w2889, none, some w123, some w93, none, none,
  none, none, some w10123, some w82, some w3060, some w2676, some w684, some w546, none, none, none, none,
  none, some w992, some w86, none, some w564, some w1274, none, none, none, none, none, none,
  some w10186, some w90, none, none, none, none, none, none, none, none, none, some w11430,
  some w113, some w11597, none, none, none, none, none, none, none, none, some w11463, some w1485,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14475, none, none,
  none, some w7791, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4971, none, some w4762,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2961
]
private def group58_pathWords38 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 444690813970, 517983327250, 581519358610,
  0, 728120906770, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 581518922260, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 581492613445, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 701490174070, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 701778438535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726407657080, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147818305, 13581641025, 18579163425, 23211909921, 27792651585, 32365569345, 36344932641,
  0, 45507564321, 0, 0, 13226113170, 18630613554, 23211909906, 0, 32373953554,
  36946990098, 40926139410, 45507564306, 0, 0, 0, 18630611475, 22568077155, 27792643155,
  32365430115, 0, 40926265635, 45507564563, 0, 0, 0, 0, 22388707860,
  27793175060, 31763108372, 36343288340, 40926261780, 45507555860, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 0, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32365430070, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36810543975, 41391572327, 45400478567, 0,
  0, 0, 0, 0, 0, 0, 0, 39212889720, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1094088850, 0, 0,
  0, 2271433746, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271556116, 0, 2844222228, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837526136
]⟩

private def group58_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095848207, group58_pathWords38, 3, [1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 48
  validPaths := (show group58_pathWords38.checked 17902095848207 = true from checked_of_cells (cells := group58_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, none, some w59, some w148, none, some w11, none, none,
  none, some w2, none, none, some w1117, none, none, none, none, none, none, none,
  some w1252, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w401, none, none, some w135, none, none, none, none, none, some w4, some w15608, some w4410,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w4655, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w14, none, some w4345, none,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w73, none, some w15121, none, none, some w165, none, none, none, none,
  none, none, some w21, none, none, some w1676, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w3293, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  some w4117, none, some w12549, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w9103, none, some w515, none, none, some w3383,
  none, none, none, none, none, none, some w1139, none, none, some w4550, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group58_pathWords39 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 0, 517983327265, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  0, 0, 0, 0, 0, 0, 361337686435, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 517983310405, 581451813445, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700454283655, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23211909921, 0, 32365631025, 0,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909924,
  0, 32373956900, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 0, 32373936709, 0, 0, 45507547717, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 43861158279, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 1450742321, 0, 2022851937,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1444129060, 0, 2023371044, 0, 0, 2844221732, 0, 0, 0,
  0, 0, 0, 2023371333, 0, 0, 2737407845, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group58_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095848983, group58_pathWords39, 2, [0, 3, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group58_pathWords39.checked 17902095848983 = true from checked_of_cells (cells := group58_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, none, some w464, none, none,
  some w26, some w2, some w698, none, some w422, some w453, none, some w50, none, none, none, none,
  some w609, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  some w72, none, none, some w135, none, none, none, none, none, some w31, some w2835, some w2310,
  none, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w2926, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, none, some w3063, some w1067,
  none, none, none, none, some w950, some w51, some w15, none, some w1312, some w607, some w124, some w88,
  none, none, none, some w134, some w2882, none, some w7353, none, some w123, some w93, none, none,
  none, none, some w787, some w82, some w3401, some w2676, none, some w546, none, none, none, none,
  none, some w992, some w86, some w3540, some w564, some w1359, none, none, none, none, none, none,
  some w1022, some w90, none, none, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w8406, some w4970, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230
]
private def group58_pathWords40 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517983327250, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 517983314245, 581492613445, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 701778438535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 0, 32365569345, 36946732353,
  0, 0, 0, 0, 13226113170, 18630613554, 23211909906, 0, 31763544722,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22568077155, 0,
  32365761555, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 32373957140, 36343288340, 0, 45507555860, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36946977093, 40926126405, 45507551557, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2022846789, 2271420741, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671
]⟩

private def group58_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095849999, group58_pathWords40, 3, [4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group58_pathWords40.checked 17902095849999 = true from checked_of_cells (cells := group58_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, some w1472, none, some w13, none, none,
  none, some w2, some w136, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, some w211, none,
  none, some w1680, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1804, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, none, some w340, some w14, none, none, none,
  none, some w1275, none, none, none, some w359, some w15, none, none, none, none, some w1349,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w73, none, none, none, none, some w474, none, none, none, none,
  none, none, none, none, none, some w3069, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23377, none, some w786,
  some w4306, none, none, none, none, some w1843, none, none, none, some w3257, some w829, none,
  none, none, none, some w8466, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w9983, none, none, none, none, some w14767,
  none, none, none, none, none, none, none, none, none, some w25470
]
private def group58_pathWords41 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 581519517985, 0,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 0, 700391650885, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726406551160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 0, 18916942625, 23211909921, 0, 0, 0,
  0, 45507560225, 0, 0, 0, 18916942610, 23211909906, 0, 0,
  0, 0, 45507560210, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909924,
  0, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 43798525509, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 696738865, 0, 1164413217, 1416071457, 0, 0,
  0, 0, 2844222497, 0, 0, 0, 1182308914, 1450744370, 0,
  0, 0, 0, 2844222514, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742324, 0, 0, 0, 0, 2737407844, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2837525605
]⟩

private def group58_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095852087, group58_pathWords41, 2, [0, 1, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group58_pathWords41.checked 17902095852087 = true from checked_of_cells (cells := group58_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w11628, none, some w3, some w137, none, none, none, none, some w32563, none, none,
  some w7438, some w2, some w136, none, none, some w31401, none, some w8095, none, none, none, none,
  none, none, none, some w31400, none, some w10483, none, none, none, none, some w15519, some w344,
  some w5072, none, none, some w135, none, none, none, none, none, none, none, none,
  none, some w1680, none, none, none, none, none, none, some w4200, none, none, none,
  none, none, none, none, none, none, none, some w4648, none, none, none, none,
  none, none, none, none, none, none, some w4653, some w32782, none, none, none, none,
  none, none, none, none, none, some w4657, none, none, none, none, none, none,
  none, none, none, none, none, some w971, none, some w340, some w14, none, none, none,
  none, some w6518, none, none, none, some w359, some w15, none, none, none, none, some w8644,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w26337, none, none, none, none, some w474, none, none, none, none,
  none, none, none, none, none, some w3069, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23378, none, some w786,
  some w4306, none, none, none, none, some w25749, none, none, none, some w3257, some w829, none,
  none, none, none, some w1641, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w23633, none, none, none, none, some w25479,
  none, none, none, none, none, none, none, none, none, some w4550
]
private def group58_pathWords42 : PathTable 10 := ⟨#[
  0, 153168077905, 0, 298089816865, 362514326305, 0, 0, 0, 0,
  700776408145, 0, 0, 251665990930, 298089816850, 362514326290, 0, 0, 581503629970,
  0, 728120971570, 0, 0, 0, 0, 0, 0, 0,
  581503625635, 0, 728120971555, 0, 0, 0, 0, 348490663780, 444690800980,
  517983049060, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 700391650885, 0, 0, 0, 0,
  0, 0, 517983049030, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147390055, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265218680, 726438069880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700638848905,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 0, 18916942625, 23211909921, 0, 0, 0,
  0, 43798525521, 0, 0, 0, 18916942610, 23211909906, 0, 0,
  0, 0, 45507560722, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 21796325220,
  0, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 43798525509, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 696738897, 0, 1164413217, 1416071457, 0, 0,
  0, 0, 2844222545, 0, 0, 0, 1182308914, 1450744370, 0,
  0, 0, 0, 2844222738, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1361676132, 0, 0, 0, 0, 2837648740, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2737407845
]⟩

private def group58_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095852103, group58_pathWords42, 2, [0, 1, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group58_pathWords42.checked 17902095852103 = true from checked_of_cells (cells := group58_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w100, some w3873, some w31403, none, some w2624, none, none,
  none, some w2, some w136, none, none, none, none, some w2623, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, some w211, none,
  none, some w3012, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w32774, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w25874, none, some w340, some w14, none, none, none,
  none, some w141, none, none, none, some w359, some w15, none, none, none, none, some w142,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w73, none, none, none, none, some w365, none, none, none, none,
  none, none, none, none, none, some w4388, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w9089, none, some w786,
  some w4306, none, none, none, none, some w1843, none, none, none, some w3257, some w829, none,
  none, none, none, some w2207, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w23646, none, none, none, none, some w25471,
  none, none, none, none, none, none, none, none, none, some w4550
]
private def group58_pathWords43 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 444690813985, 517983265825, 581503789345, 0,
  728120972065, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 728120972050, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 0, 728120959285, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726406612600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147822385, 0, 18916942625, 23211909921, 0, 0, 0,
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
  0, 0, 0, 696739121, 0, 1164413217, 1416071457, 0, 0,
  0, 0, 2844222497, 0, 0, 0, 1182308914, 1450744370, 0,
  0, 0, 0, 2844222770, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1395230564, 0, 0, 0, 0, 2837525860, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2737407845
]⟩

private def group58_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095852311, group58_pathWords43, 2, [0, 1, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group58_pathWords43.checked 17902095852311 = true from checked_of_cells (cells := group58_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w1558, some w148, none, some w11, none, none,
  none, some w2, some w136, none, some w1117, none, none, none, none, none, none, none,
  some w1252, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w401, none, none, some w135, none, none, none, none, none, some w4, some w5334, some w4410,
  none, some w1177, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w4655, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w340, some w14, none, some w820, none,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w73, none, some w4153, none, none, some w1506, none, none, none, none,
  none, none, some w21, none, none, some w1676, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w29164, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  some w4306, none, some w17411, none, none, some w1843, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w9103, none, some w515, none, none, some w3383,
  none, none, none, none, none, none, some w1139, none, none, some w25480, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group58_pathWords44 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983061345, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 517983003970, 0,
  0, 0, 0, 0, 0, 0, 361337686435, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 517983049285, 581451813445, 0, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700454283655, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18916942625, 23211909921, 0, 31763634737, 0,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909924,
  0, 32365549140, 0, 0, 45507547940, 0, 0, 0, 0,
  0, 0, 32373936709, 0, 0, 45507547717, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 43778320775, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 1416071457, 0, 1984076337,
  0, 0, 2844222497, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1444129060, 0, 2023371044, 0, 0, 2844221732, 0, 0, 0,
  0, 0, 0, 2023371333, 0, 0, 2837648965, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group58_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095853079, group58_pathWords44, 2, [0, 3, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group58_pathWords44.checked 17902095853079 = true from checked_of_cells (cells := group58_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w59, some w148, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, some w211, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, none, some w2211, some w188,
  some w79, some w41, none, none, some w17, some w359, some w15, none, some w254, none, none, none,
  none, none, none, some w134, some w2330, none, none, some w324, some w16, some w445, none, none,
  none, none, some w73, some w22, some w1643, none, none, some w165, none, none, none, none,
  none, some w87, some w21, some w1872, some w160, some w475, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, some w3293, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w4306, none, some w17459, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1139
]
private def group58_pathWords45 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983327265, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 0, 32373957665, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 32373957954,
  0, 0, 0, 0, 0, 0, 18630611475, 22657143315, 0,
  0, 36344965539, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 32365426260, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36343288389, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 43861158279, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416071457, 0, 2022852145,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333
]⟩

private def group58_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095856151, group58_pathWords45, 3, [0, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group58_pathWords45.checked 17902095856151 = true from checked_of_cells (cells := group58_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w1370, none, some w148, none, some w11, none, none,
  some w26, some w2, some w285, some w845, none, some w745, none, some w50, none, none, none, none,
  none, some w859, none, some w279, none, some w0, none, none, none, none, some w27, none,
  none, some w311, none, some w135, none, none, none, none, none, some w31, none, some w13385,
  none, some w6580, none, none, none, none, none, none, some w34, some w3564, none, some w2618,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, some w1249, some w820, none,
  some w79, some w41, none, none, some w17, some w51, some w15, some w1035, some w1312, none, some w124, some w88,
  none, none, none, some w134, some w6449, some w5532, some w1166, some w4594, some w16, some w93, none, none,
  none, none, some w787, some w82, none, some w2980, some w928, some w4014, none, none, none, none,
  none, some w992, some w86, some w5263, some w28732, some w5583, none, none, none, none, none, none,
  some w1022, some w90, some w1200, some w1390, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w4012, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24807, some w1141, none, none, none, none, none, none, none, none,
  none, some w14761
]
private def group58_pathWords46 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 434902833265, 0, 581519448625, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 434890119730, 0, 591146739010,
  0, 728121033010, 0, 0, 0, 0, 0, 434900535715, 0,
  581519354275, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 591147571045, 0, 700417935205, 0, 0, 0, 0,
  0, 0, 517983048790, 580150436950, 0, 700776387670, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 27793175105, 31763634737, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793174850, 31763544722,
  0, 40926265650, 45507564562, 0, 0, 0, 18630611475, 23211877395, 27181811475,
  31763540387, 36813760275, 40926265875, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 0, 36812453460, 41391584852, 45402388052, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36259402309, 41391757157, 43798524229, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 40920884310, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43779511337, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586984824,
  2736019064, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737051529
]⟩

private def group58_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095876639, group58_pathWords46, 3, [7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group58_pathWords46.checked 17902095876639 = true from checked_of_cells (cells := group58_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w1472, none, some w13, none, none,
  some w26, some w2, some w824, some w1982, none, some w1880, none, some w12, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, some w311, none, some w135, none, none, none, none, none, some w31, none, none,
  none, some w3008, none, none, none, none, none, none, some w34, some w31299, none, some w2618,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, none, some w291, none, none, none, some w18665,
  none, some w449, none, none, none, some w51, none, none, none, some w2977, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2980, none, some w4014, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w114,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w5203, none, some w786,
  none, none, none, some w250, none, some w2664, none, none, none, some w9092, none, none,
  none, some w1021, none, some w6868, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w24248, none, some w9159,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25484
]
private def group58_pathWords47 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 581519517985, 0,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 434926880530, 0, 591149754130,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 701172909925, 0, 0, 0, 0,
  0, 0, 517983048790, 580132680790, 0, 700776387670, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 0, 18630611505, 0, 0, 0, 36812641905,
  0, 45507564593, 0, 0, 0, 18630613554, 0, 0, 0,
  36344969874, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 36812453460, 0, 45402388052, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 696739137, 0, 1164413217, 0, 0, 0,
  2271560481, 0, 2844222785, 0, 0, 0, 1135183634, 0, 0,
  0, 2271560466, 0, 2739234578, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2266143284, 0, 2737407764, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837660024
]⟩

private def group58_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095876655, group58_pathWords47, 2, [0, 1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group58_pathWords47.checked 17902095876655 = true from checked_of_cells (cells := group58_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w1370, none, some w1472, none, some w13, none, none,
  none, some w2, none, some w1982, none, some w1880, none, some w12, none, none, none, none,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w311, none, some w135, none, none, none, none, none, some w4, none, some w6208,
  none, none, none, none, none, none, none, none, some w5, some w3564, none, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1804, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, none, none, none, some w448, none, some w18665,
  none, some w41, none, none, none, none, none, some w26708, none, some w2977, none, some w204,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w23, none, some w1390, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w37,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12441, none, none,
  none, some w149, none, some w250, none, some w5225, none, none, none, none, none, some w312,
  none, some w1021, none, some w6868, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2658, none, some w17873, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25501
]
private def group58_pathWords48 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434902833265, 0, 581519517985, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 434926880530, 0, 591149754130,
  0, 728121033490, 0, 0, 0, 0, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 591149537125, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 580150436950, 0, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726406551160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 0, 0, 0, 27793175585, 0, 36812641905,
  0, 45507564577, 0, 0, 0, 0, 0, 27182332050, 0,
  36344969874, 0, 45507564594, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946650198, 0, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 607819889, 0, 0, 0, 1737073441, 0,
  2271560481, 0, 2737067633, 0, 0, 0, 0, 0, 1737073426,
  0, 2271560466, 0, 2739234578, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2266178646, 0, 2837525590, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837721464
]⟩

private def group58_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095876663, group58_pathWords48, 2, [0, 1, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group58_pathWords48.checked 17902095876663 = true from checked_of_cells (cells := group58_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, some w845, none, some w453, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, some w344,
  none, some w311, none, some w4209, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w2618,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w691, some w291, some w14, none, none, none,
  none, some w6518, none, none, some w436, some w5797, some w15, some w5530, some w1312, some w2753, some w124, some w88,
  none, none, none, some w134, none, some w2746, some w1166, some w2499, some w123, some w93, none, none,
  none, none, some w787, some w82, some w895, some w2980, some w928, some w29282, none, none, none, none,
  none, some w400, some w86, some w958, none, some w5583, none, none, none, none, none, none,
  some w479, some w90, none, some w11577, none, none, none, none, none, none, none, some w662,
  some w113, some w838, none, none, none, none, none, none, none, none, some w711, some w2506,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6382, none, none,
  none, some w894, none, some w1641, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6858, none, some w3521,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3962
]
private def group58_pathWords49 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 434890119730, 0, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 591147398740, 0, 700776408340, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700776387670, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 13581641025, 18630611505, 23211909921, 0, 0, 0,
  0, 43798525521, 0, 0, 15729124626, 18546727474, 23211909906, 27136662066, 31763544722,
  36344773266, 40926265650, 45507564562, 0, 0, 0, 18630611475, 0, 27180632355,
  31763540387, 36344768931, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 32373940564, 36812453460, 41391584852, 43798524244, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36946712421, 0, 43798524229, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 0, 43798524246, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 45402379896,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1098422834, 0, 0,
  0, 2271559986, 0, 2844222738, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2309169492, 0, 2844222740, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736871032
]⟩

private def group58_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095876687, group58_pathWords49, 3, [1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group58_pathWords49.checked 17902095876687 = true from checked_of_cells (cells := group58_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, none, some w148, none, some w11, none, none,
  none, some w2, none, some w661, none, some w745, none, none, none, none, none, some w1026,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, some w13316,
  none, some w3433, none, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w3564, none, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w3732, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w5234, some w291, some w14, none, some w820, none,
  some w79, some w41, none, none, some w436, some w5797, some w15, some w5530, some w1413, some w2753, some w1694, some w1132,
  none, none, none, some w134, some w1741, some w3528, none, some w4594, some w16, some w4827, none, none,
  none, none, some w14949, some w22, some w6117, some w2980, some w1225, some w1131, none, none, none, none,
  none, some w400, some w21, some w5263, none, some w1241, none, none, none, none, none, none,
  some w479, some w23, some w1200, some w11577, none, none, none, none, none, none, none, some w15230,
  some w35, some w8599, none, none, none, none, none, none, none, none, some w15333, some w2506,
  none, none, none, none, none, none, none, none, none, some w4012, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, some w5215, none, some w2740,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6407, none, some w17784, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25109
]
private def group58_pathWords50 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 591146739010,
  0, 0, 0, 0, 0, 283826948515, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 434186593060,
  0, 581516372260, 0, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 580150436950, 0, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700472181400, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 15722632817, 18630611505, 23211909921, 0, 31763634737, 0,
  40926265905, 45507564577, 0, 0, 15729124626, 18546727474, 23211909906, 27136662066, 32373937474,
  36344773266, 41390925122, 45507563826, 0, 0, 0, 18630611475, 22583675299, 27792655635,
  0, 36813760275, 40926265875, 45403694867, 0, 0, 0, 0, 21869732644,
  27793174820, 31760558372, 36812453460, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 36259402309, 0, 45507228229, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 40920884310, 43798524246, 0, 0,
  0, 0, 0, 0, 0, 36946724119, 41390589287, 43777272199, 0,
  0, 0, 0, 0, 0, 0, 0, 41391772024, 45402379896,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43779511337, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 2271548196, 0, 2844201764, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309169494, 0, 2737066358, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737066360
]⟩

private def group58_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095876695, group58_pathWords50, 3, [3, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 53
  validPaths := (show group58_pathWords50.checked 17902095876695 = true from checked_of_cells (cells := group58_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, none, some w464, none, none,
  some w26, some w2, none, some w845, none, some w453, none, some w50, none, none, none, some w476,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, some w13317,
  none, some w3434, none, some w580, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w13387, none, some w2618,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w291, some w14, some w8485, some w1572, some w2754,
  none, some w1037, none, none, some w10112, some w51, some w15, none, some w1270, some w7377, some w124, some w88,
  none, none, none, some w134, none, some w3976, some w1166, some w27645, some w123, some w176, none, none,
  none, none, some w787, some w82, some w6914, some w18576, some w1116, some w920, none, none, none, none,
  none, some w146, some w86, some w958, none, some w5583, none, none, none, none, none, none,
  some w159, some w18577, some w18961, some w5597, none, none, none, none, none, none, none, some w10237,
  some w113, some w838, none, none, none, none, none, none, none, none, some w11518, some w114,
  none, none, none, none, none, none, none, none, none, some w11576, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4114, none, none, none,
  none, some w894, none, some w17951, none, none, none, none, none, none, none, some w24361,
  none, some w25504, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25117
]
private def group58_pathWords51 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 434890119730, 0, 581519358610,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 434390009620,
  0, 581517812500, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147647350, 0, 700776387670, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611505, 23211909921, 27149375601, 32373941569, 36344863281,
  0, 45507564081, 0, 0, 15729103954, 18630613554, 23211909906, 0, 32373937234,
  36946671186, 40926265650, 45507564562, 0, 0, 0, 18630611475, 0, 27792659475,
  31763540387, 36260096419, 40926265635, 45507564051, 0, 0, 0, 0, 23211877140,
  27793175060, 31761998612, 36259402324, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 36946712421, 0, 43798524229, 0, 0, 0,
  0, 0, 0, 32373936726, 36259402326, 41391833462, 45507228246, 0, 0,
  0, 0, 0, 0, 0, 36946727959, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 41391833464, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43794044809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070290, 0, 0, 0,
  0, 2271559986, 0, 2844202066, 0, 0, 0, 0, 0,
  0, 0, 2300929811, 0, 2837800723, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737127800
]⟩

private def group58_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095876751, group58_pathWords51, 3, [1, 2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group58_pathWords51.checked 17902095876751 = true from checked_of_cells (cells := group58_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1370, none, some w148, none, some w11, none, none,
  none, some w2, none, none, none, some w745, none, none, none, none, none, none,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w7471, none, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w3564, none, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w3732, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, none, some w8485, none, some w2754,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w22, none, some w18576, none, some w8637, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w18577, none, some w5597, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w37,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, some w149, none, some w751, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, some w12564, none, some w2740,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2143, none, some w10098, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1581
]
private def group58_pathWords52 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434902833265, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 0, 0, 0, 0, 0, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146738980, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 580150436950, 0, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700472181400, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 0, 27149375601, 0, 36344863281,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793174820, 0, 36259402324, 0, 45507228244, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36259402326, 0, 45507228246, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 1737073441, 0,
  2271560241, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 2266212644, 0, 2844201764, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309165654, 0, 2844201558, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735887992
]⟩

private def group58_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095876759, group58_pathWords52, 2, [0, 3, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group58_pathWords52.checked 17902095876759 = true from checked_of_cells (cells := group58_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, some w477, none, some w453, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, some w2183, none, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w2618,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, some w3153, none, some w1421,
  none, some w141, none, none, some w950, some w4563, some w15, some w4569, some w851, some w4796, some w124, some w142,
  none, none, none, some w134, none, some w2746, some w1166, none, some w123, some w93, none, none,
  none, none, some w787, some w82, some w3060, some w11431, some w684, some w1276, none, none, none, none,
  none, some w992, some w86, some w958, none, some w5583, none, none, none, none, none, none,
  some w1022, some w7901, none, some w5877, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w9393,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6382, none, none,
  none, some w3514, none, some w2207, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4971, none, some w9159,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5790
]
private def group58_pathWords53 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 444690813970, 0, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 581518922260, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700776387670, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 27792651585, 0, 36344932641,
  0, 45507564321, 0, 0, 13226113170, 18583488274, 23211909906, 27173422866, 32373953554,
  36946929426, 40926265650, 45507564306, 0, 0, 0, 18630611475, 0, 27180632355,
  31763540387, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 31763108372, 36812711700, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36946712421, 0, 43798524229, 0, 0, 0,
  0, 0, 0, 32365548630, 36258292566, 0, 45507224406, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 45402636664,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1098422834, 0, 0,
  0, 2309182482, 0, 2844222770, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271556116, 0, 2737407764, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837665400
]⟩

private def group58_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095876879, group58_pathWords53, 3, [1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 42
  validPaths := (show group58_pathWords53.checked 17902095876879 = true from checked_of_cells (cells := group58_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w148, none, some w11, none, none,
  none, some w2, none, none, none, some w745, none, none, none, none, none, none,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, some w6981,
  none, some w7002, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w3564, none, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w3732, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, none, some w4777, none, some w1421,
  none, some w141, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w22, none, some w1996, none, some w365, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w7901, none, some w5877, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w29735,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, some w149, none, some w2067, none, some w2437, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, some w1476, none, some w8442,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2658, none, some w8461, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17797
]
private def group58_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 0, 0, 0, 0, 0, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 434774765860,
  0, 591150870820, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 580150436950, 0, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700472181400, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 0, 27792655665, 0, 36344932641,
  0, 45507564321, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793174820, 0, 36344932644, 0, 45507564324, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36258292566, 0, 45507224406, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45403681144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 1737073441, 0,
  2309182497, 0, 2844222769, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 2271555876, 0, 2740351268, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2266178646, 0, 2844201814, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2740199800
]⟩

private def group58_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095876887, group58_pathWords54, 2, [0, 3, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group58_pathWords54.checked 17902095876887 = true from checked_of_cells (cells := group58_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, some w730, some w845, none, some w453, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  some w401, some w311, none, some w13458, none, none, none, none, none, some w31, none, none,
  none, some w2775, none, none, none, none, none, none, some w34, none, none, some w2618,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, none, none, none,
  none, none, none, none, some w950, some w1540, some w15, none, some w1312, none, some w124, some w88,
  none, none, none, some w134, some w2666, some w2746, some w1166, none, some w123, some w93, none, none,
  none, none, some w787, some w82, some w4153, some w1109, some w928, some w4382, none, none, none, none,
  none, some w992, some w86, some w958, none, some w5583, none, none, none, none, none, none,
  some w1022, some w90, none, none, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6382, some w829, none,
  none, none, none, some w2963, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6389, none, none, none, none, some w9159,
  none, none, none, none, none, none, none, none, none, some w6434
]
private def group58_pathWords55 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 361154255410, 434890119730, 0, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 591147398740, 0, 700776388180, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700776407365, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700776387670, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 13226113170, 17556871730, 23211909906, 0, 31763544722,
  0, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22572140835, 27180632355,
  31763540387, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 32365549140, 36946712148, 41391584852, 43798525460, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36946712421, 0, 43798524229, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1098422834, 1450744370, 0,
  0, 0, 0, 2844221746, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742292, 0, 0, 0, 0, 2737407764, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844221765
]⟩

private def group58_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095877647, group58_pathWords55, 3, [1, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group58_pathWords55.checked 17902095877647 = true from checked_of_cells (cells := group58_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, some w1370, some w1558, some w148, none, some w11, none, none,
  some w15513, some w2, none, none, some w1117, some w745, none, none, none, none, none, none,
  some w1252, some w859, none, some w31305, none, some w0, none, none, none, none, some w7, none,
  some w401, some w311, none, some w13458, none, none, none, none, none, some w4, none, some w4410,
  none, some w1177, none, none, none, none, none, none, some w5, some w3564, none, some w789,
  none, none, none, none, none, none, none, some w15649, none, some w4655, none, none,
  none, none, none, none, none, none, some w19798, some w3732, none, none, none, none,
  none, none, none, none, none, some w19872, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14, none, none, some w2123,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5263, none, some w1676, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w29227,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w4117, none, none, some w751, none, some w17794, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, none, some w7835, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4555
]
private def group58_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 434902833265, 517983061345, 581519448625, 0,
  728121033265, 0, 0, 251665671490, 298089816850, 0, 0, 517983003970, 591146739010,
  0, 0, 0, 0, 0, 0, 361337686435, 434900535715, 0,
  580195199395, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 591147398740, 0, 700776388180, 0, 0, 0, 0, 0,
  444690797125, 0, 581451813445, 0, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 580150436950, 0, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591147587095, 0, 700454283655, 0, 0,
  0, 0, 0, 0, 0, 0, 662268371320, 700472181400, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700689291145,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 23211909921, 0, 0, 36946724193,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 36259402309, 0, 45507547717, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43793080696,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450742321, 0, 0,
  2271560241, 0, 2737407841, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 0, 2844201541, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837649016
]⟩

private def group58_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095877655, group58_pathWords56, 2, [0, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group58_pathWords56.checked 17902095877655 = true from checked_of_cells (cells := group58_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, none, some w464, none, none,
  some w26, some w2, some w698, some w845, some w793, some w453, none, some w50, none, none, none, some w4015,
  some w609, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  some w72, some w13363, none, some w2706, none, none, none, none, none, some w31, none, some w5074,
  none, some w800, none, none, none, none, none, none, some w34, none, none, some w2618,
  none, none, none, none, none, none, none, some w13389, none, some w6581, none, none,
  none, none, none, none, none, none, some w13429, some w411, none, none, none, none,
  none, none, none, none, none, some w13456, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, none, none, some w1067,
  none, none, none, none, some w950, some w51, some w15, none, some w1312, some w1273, some w124, some w88,
  none, none, none, some w134, some w26365, some w2746, some w7353, none, some w123, some w93, none, none,
  none, none, some w787, some w82, some w582, some w8531, some w3409, some w1451, none, none, none, none,
  none, some w992, some w86, some w27644, some w1288, some w1359, none, none, none, none, none, none,
  some w1022, some w90, none, none, none, none, none, none, none, none, none, some w904,
  some w13131, some w838, none, none, none, none, none, none, none, none, some w1002, some w13180,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w1685, some w24249, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24363
]
private def group58_pathWords57 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 361107130210, 434890119730, 517982995810, 581519358610,
  0, 728121033010, 0, 0, 0, 297998453155, 361086028195, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 580150437460, 0, 728115652180, 0, 0, 0, 0, 0,
  444690800965, 0, 581474857285, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700776387670, 0, 0, 0,
  0, 0, 0, 0, 591147717655, 0, 700420860295, 0, 0,
  0, 0, 0, 0, 0, 0, 662270460280, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700722714505,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 0, 0, 36946732353,
  0, 0, 0, 0, 13226113170, 18630613554, 23211909906, 0, 31763544722,
  36946658658, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22573099427, 27180632355,
  32365761555, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 32373941844, 36342178580, 40920884820, 45507552020, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36259402341, 40926064965, 45507551557, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391903767, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43795169656,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371284, 2266179156, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2300990487
]⟩

private def group58_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095878671, group58_pathWords57, 3, [3, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group58_pathWords57.checked 17902095878671 = true from checked_of_cells (cells := group58_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w1370, none, some w148, none, some w11, none, none,
  none, some w2, none, none, none, some w745, none, none, none, none, none, some w4015,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w13363, none, some w2706, none, none, none, none, none, some w4, none, some w3085,
  none, none, none, none, none, none, none, none, some w5, some w3564, none, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w3732, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w5234, some w291, some w14, none, some w820, none,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, none, some w1694, none,
  none, none, none, some w134, some w1741, some w5532, none, some w4594, some w16, some w4827, none, none,
  none, none, some w73, some w22, some w582, some w4795, some w3409, some w6187, none, none, none, none,
  none, some w87, some w21, some w5263, some w6155, some w1241, none, none, none, none, none, none,
  some w96, some w23, some w1200, some w1390, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w4012, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2655, some w786,
  none, none, none, none, none, some w1815, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6384, none, none, none, none,
  none, some w2115, none, none, none, none, none, none, none, none, none, some w2740
]
private def group58_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434902833265, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 0, 0, 0, 0, 297998453155, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 580150437460, 0, 728115652180, 0, 0, 0, 0, 0,
  444690797125, 0, 591146738245, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 580150436950, 0, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700472181400, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15722632817, 18630611505, 23211909921, 0, 31763634737, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 41390925122, 0, 0, 0, 0, 18630611475, 22583675299, 27181811475,
  0, 36813760275, 40926265875, 45403694867, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946671140, 40920884820, 45507225172, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36259402309, 41390924357, 45507228229, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40920884310, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43779511337, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983070241, 1164413217, 0, 0, 0,
  0, 0, 2844222001, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413219, 0,
  0, 0, 0, 0, 2844221971, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844201764
]⟩

private def group58_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095878679, group58_pathWords58, 3, [0, 2, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group58_pathWords58.checked 17902095878679 = true from checked_of_cells (cells := group58_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, some w845, some w422, some w453, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, some w10421, none, some w3204, none, none, none, none, none, some w31, none, some w2310,
  none, some w374, none, none, none, none, none, none, some w34, none, none, some w2618,
  none, none, none, none, none, none, none, some w39, none, some w2926, none, none,
  none, none, none, none, none, none, some w47, some w9503, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, none, some w3063, none,
  none, none, none, none, some w12767, some w51, some w15, none, some w1312, some w607, some w124, some w88,
  none, none, none, some w134, some w2882, some w2746, some w2889, none, some w123, some w93, none, none,
  none, none, some w787, some w82, some w1643, some w2676, some w4002, some w546, none, none, none, none,
  none, some w992, some w86, some w13010, some w564, some w1274, none, none, none, none, none, none,
  some w1022, some w90, none, none, none, none, none, none, none, none, none, some w9302,
  some w113, some w9394, none, none, none, none, none, none, none, none, some w10257, some w114,
  none, none, none, none, none, none, none, none, none, some w6520, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6382, none, none,
  none, some w12588, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17544, none, some w4762,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w10071
]
private def group58_pathWords59 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 434890119730, 517983327250, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 580132681300, 0, 728115590740, 0, 0, 0, 0, 0,
  444690800965, 0, 581492613445, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700776387670, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 701778438535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726443311480, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 0, 32365569345, 0,
  0, 0, 0, 0, 14583691410, 18630613554, 23211909906, 0, 31763544722,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22568077155, 27180632355,
  32365430115, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 32365426260, 36343288340, 40920823380, 45507555860, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36812779845, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36812772375, 41391572327, 45402706967, 0,
  0, 0, 0, 0, 0, 0, 0, 39248544120, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861153673, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1098422834, 0, 0,
  0, 2309187346, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2300798740, 0, 2844222228, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2741322104
]⟩

private def group58_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095880719, group58_pathWords59, 3, [1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group58_pathWords59.checked 17902095880719 = true from checked_of_cells (cells := group58_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1370, some w59, some w148, none, some w11, none, none,
  none, some w2, none, none, none, some w745, none, some w3740, none, none, none, none,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w10421, none, some w3204, none, none, none, none, none, some w4, none, some w3312,
  none, some w18, none, none, none, none, none, none, some w5, some w3564, none, some w789,
  none, none, none, none, none, none, none, some w3086, none, none, none, none,
  none, none, none, none, none, none, some w5087, some w32795, none, none, none, none,
  none, none, none, none, none, some w5092, none, none, none, none, none, none,
  none, none, none, none, none, none, some w5234, some w291, some w14, none, some w4345, some w188,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w254, none, some w4802, none,
  none, none, none, some w134, some w1741, some w5532, none, some w4594, some w16, some w4827, none, none,
  none, none, some w73, some w22, some w1643, some w3844, some w4002, some w165, none, none, none, none,
  none, some w87, some w21, some w5263, some w160, some w1241, none, none, none, none, none, none,
  some w96, some w23, some w1200, some w1390, none, none, none, none, none, none, none, some w27908,
  some w4614, some w29738, none, none, none, none, none, none, none, none, some w28291, some w6175,
  none, none, none, none, none, none, none, none, none, some w4012, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, none, some w12568, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12564, none, some w2740,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2961
]
private def group58_pathWords60 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434902833265, 517983327265, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 728115668290, 0, 0, 0, 0, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 580132681300, 0, 728115590740, 0, 0, 0, 0, 0,
  444690797125, 0, 591151960645, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 580150436950, 0, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591151841815, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662336446840, 726459101560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701778499465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15722632817, 18630611505, 23211909921, 0, 32365631025, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  0, 40920900930, 0, 0, 0, 0, 18630611475, 22583675299, 27181811475,
  0, 36813760275, 40926265875, 45403694867, 0, 0, 0, 0, 23211909924,
  27793174820, 32365426260, 36946997540, 40920823380, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36259402309, 40926122565, 45507228229, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40920884310, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36813759255, 41396027927, 45403693847, 0,
  0, 0, 0, 0, 0, 0, 0, 39264334200, 43861156216,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43779511337, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 0,
  2271455521, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2266212644, 0, 2844201764, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837526136
]⟩

private def group58_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095880727, group58_pathWords60, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 53
  validPaths := (show group58_pathWords60.checked 17902095880727 = true from checked_of_cells (cells := group58_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w1370, none, some w148, none, some w11, none, none,
  none, some w2, some w136, none, none, some w745, none, none, none, none, none, none,
  some w6975, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w311, none, some w135, none, none, none, none, none, some w4, some w211, some w3310,
  none, some w1680, none, none, none, none, none, none, some w5, some w3564, none, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w3732, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w10136, some w820, some w7906,
  some w79, some w41, none, none, some w17, some w359, some w15, none, none, some w6930, some w1694, none,
  none, none, none, some w134, some w2330, some w5532, none, some w4594, some w16, some w445, none, none,
  none, none, some w73, some w22, none, some w2980, some w928, some w4014, none, none, none, none,
  none, some w87, some w21, some w5263, some w6501, some w1241, none, none, none, none, none, none,
  some w321, some w27643, some w1200, some w5596, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w4012, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w4306, none, none, some w751, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631
]
private def group58_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 434902833265, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 591146739010,
  0, 0, 0, 0, 0, 0, 370476026275, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591147398725, 0, 700391650885, 0, 0, 0, 0,
  0, 0, 517982987350, 580150436950, 0, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700472181400, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 26880940145, 31763634737, 36343814705,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 0,
  36946671170, 41390925122, 0, 0, 0, 0, 18630611475, 22657143315, 27181811475,
  0, 36813760275, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36812453460, 41391584852, 45402388052, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36259402309, 41391584837, 45507228229, 0, 0, 0,
  0, 0, 0, 32373936710, 36259402310, 40920884310, 45507228230, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43779511337, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416071457, 0, 0,
  2271560241, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637
]⟩

private def group58_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095884823, group58_pathWords61, 3, [0, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group58_pathWords61.checked 17902095884823 = true from checked_of_cells (cells := group58_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w182, none, some w148, none, some w11, none, none,
  some w26, some w2, some w285, some w636, none, some w549, none, some w50, none, none, none, none,
  none, some w458, none, some w279, none, some w0, none, none, none, none, some w27, none,
  none, some w97, none, some w135, none, none, none, none, none, some w31, none, some w4414,
  none, some w6580, none, none, none, none, none, none, some w34, some w4028, none, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6885, some w291, some w14, some w1249, some w820, none,
  some w79, some w41, none, none, some w17, some w51, some w15, some w1035, some w1312, none, some w124, some w88,
  none, none, none, some w134, some w6449, some w277, some w1166, some w5018, some w16, some w5590, none, none,
  none, none, some w787, some w82, none, some w407, some w343, some w474, none, none, none, none,
  none, some w992, some w86, some w6476, some w7405, some w929, none, none, none, none, none, none,
  some w1022, some w90, some w774, some w943, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w5859, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17699, some w1141, none, none, none, none, none, none, none, none,
  none, some w17769
]
private def group58_pathWords62 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 434906896945, 0, 581519448625, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 434886056050, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  581519354275, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 591146526565, 0, 700417935205, 0, 0, 0, 0,
  0, 0, 517983048790, 580519138390, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15722833217, 18630611505, 23211909921, 27793175105, 31763634737, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793174850, 31763544722,
  0, 40926265650, 45507564562, 0, 0, 0, 18630611475, 23211877395, 27181681059,
  31763540387, 36816966675, 40926265875, 45406901267, 0, 0, 0, 0, 23211877140,
  27793175060, 0, 36946736724, 41390601812, 43798525524, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36282446149, 41390712677, 45507293509, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776304937, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586919544,
  2736019064, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736007049
]⟩

private def group58_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095909407, group58_pathWords62, 3, [7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group58_pathWords62.checked 17902095909407 = true from checked_of_cells (cells := group58_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group58_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w797, none, some w721, none, some w13, none, none,
  some w26, some w2, some w824, some w636, none, some w549, none, some w12, none, none, none, none,
  none, some w458, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, some w135, none, none, none, none, none, some w31, none, some w4649,
  none, some w3008, none, none, none, none, none, none, some w34, some w4028, none, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w15, some w1845, none, some w1199, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w992, none, some w6476, none, some w929, none, none, none, none, none, none,
  none, some w90, none, some w943, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w114,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, some w312,
  none, some w1021, none, some w3648, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w9989, none, some w1686, none, some w4979, none, none,
  none, none, none, none, none, some w1866, none, some w1738, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group58_pathWords63 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 434926880545, 0, 591149754145, 0,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 434886056050, 0, 591146538610,
  0, 728121033490, 0, 0, 0, 0, 0, 434884807075, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 591149475685, 0, 701172909925, 0, 0, 0, 0,
  0, 0, 517983048790, 580519138390, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 23211909906, 27793175570, 0,
  36946859634, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792650565, 0, 36282446149, 0, 45507293509, 0, 0, 0,
  0, 0, 0, 0, 36946711638, 0, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 1737073426,
  0, 2271560466, 0, 2736019058, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737040197, 0, 2309169477, 0, 2844205381, 0, 0,
  0, 0, 0, 0, 0, 2267223126, 0, 2837648470, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group58_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095909423, group58_pathWords63, 2, [1, 4, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group58_pathWords63.checked 17902095909423 = true from checked_of_cells (cells := group58_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch10 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group58_seed0, group58_seed1, group58_seed2, group58_seed3, group58_seed4, group58_seed5, group58_seed6, group58_seed7, group58_seed8, group58_seed9, group58_seed10, group58_seed11, group58_seed12, group58_seed13, group58_seed14, group58_seed15, group58_seed16, group58_seed17, group58_seed18, group58_seed19, group58_seed20, group58_seed21, group58_seed22, group58_seed23, group58_seed24, group58_seed25, group58_seed26, group58_seed27, group58_seed28, group58_seed29, group58_seed30, group58_seed31, group58_seed32, group58_seed33, group58_seed34, group58_seed35, group58_seed36, group58_seed37, group58_seed38, group58_seed39, group58_seed40, group58_seed41, group58_seed42, group58_seed43, group58_seed44, group58_seed45, group58_seed46, group58_seed47, group58_seed48, group58_seed49, group58_seed50, group58_seed51, group58_seed52, group58_seed53, group58_seed54, group58_seed55, group58_seed56, group58_seed57, group58_seed58, group58_seed59, group58_seed60, group58_seed61, group58_seed62, group58_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group59_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w797, none, some w721, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w758,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1804, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w2072, some w291, some w14, some w448, some w2672, some w11432,
  some w80, some w41, none, none, some w17, some w51, some w15, some w1550, none, some w1199, some w85, some w204,
  none, none, none, some w134, none, some w277, none, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w407, some w343, some w474, none, none, none, none,
  none, some w87, some w21, some w284, none, some w1100, none, none, none, none, none, none,
  some w96, some w23, some w1175, some w1875, none, none, none, none, none, none, none, some w115,
  some w35, some w2549, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, none, some w2165, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group59_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434926880545, 0, 591149754145, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726406551160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 14049315105, 18630611505, 23211909921, 27793175585, 31763704097, 36816966705,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27182930034, 0,
  36946859634, 40926266130, 45507564594, 0, 0, 0, 18630611475, 0, 27181681059,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946736724, 41390601812, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 0, 45507285829, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40921805910, 45507294294, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45400409447, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 0, 2739234593, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group59_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095909431, group59_pathWords0, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group59_pathWords0.checked 17902095909431 = true from checked_of_cells (cells := group59_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, some w464, none, none,
  some w26, some w2, none, some w636, none, some w549, none, some w50, none, none, none, none,
  none, some w458, none, some w279, none, some w56, none, none, none, none, some w27, some w344,
  none, some w3311, none, some w4209, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w4028, none, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w436, none, none, some w4145, none, some w3842, none, some w88,
  none, none, none, none, none, some w2885, none, some w5018, none, some w5590, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w18580, none, some w2903, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2506,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w11039, none, none, some w312,
  none, some w894, none, some w1641, none, none, none, none, none, some w12512, none, some w24365,
  none, some w17882, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6407, none, some w6084, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3962
]
private def group59_pathWords1 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 434886056050, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 591147787540, 0, 700776408340, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 580519138390, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15729124626, 0, 0, 27132598386, 0,
  36946663026, 0, 45507564562, 0, 0, 0, 0, 0, 27131349411,
  0, 36816966675, 0, 45406901267, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36282446166, 0, 45507293526, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45402379896,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 827750546, 0, 0, 1737073426,
  0, 2271559986, 0, 2844222738, 0, 0, 0, 0, 0,
  1698769315, 0, 2301060371, 0, 2837931283, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309169494, 0, 2844205398, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736871032
]⟩

private def group59_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095909455, group59_pathWords1, 2, [1, 2, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group59_pathWords1.checked 17902095909455 = true from checked_of_cells (cells := group59_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w148, none, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w6191,
  none, some w6207, none, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w5619, none, some w3444,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w6887, some w291, some w14, none, some w820, some w4359,
  some w79, some w41, none, none, some w436, some w51, some w15, some w4145, some w1413, some w3842, none, some w1132,
  none, none, none, some w134, none, some w3528, none, some w2499, some w16, some w6531, none, none,
  none, none, some w73, some w22, some w6117, some w27660, some w1225, some w1131, none, none, none, none,
  none, some w400, some w21, some w284, none, some w588, none, none, none, none, none, none,
  some w479, some w18580, some w8582, some w2903, none, none, none, none, none, none, none, some w6138,
  some w35, some w8599, none, none, none, none, none, none, none, none, some w6500, some w2506,
  none, none, none, none, none, none, none, none, none, some w6514, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23453, some w786,
  none, none, none, none, none, some w14853, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6384, none, none, none, none,
  none, some w17882, none, none, none, none, none, none, none, none, none, some w11185
]
private def group59_pathWords2 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 434121574180,
  0, 591146608420, 0, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146599030, 0, 700436355190, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 15729108049, 18630611505, 23211909921, 0, 31763634737, 36946736721,
  40926265905, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 27132598386, 32373937474,
  36946663026, 0, 45507563826, 0, 0, 0, 18630611475, 0, 27792655635,
  0, 36344768931, 40926265875, 45507298579, 0, 0, 0, 0, 23211909924,
  27793174820, 31760558372, 36282446164, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 36946650981, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373940566, 36282446166, 41390785142, 45507293526, 0, 0,
  0, 0, 0, 0, 0, 36946662439, 41390589287, 43777272199, 0,
  0, 0, 0, 0, 0, 0, 0, 41390785144, 45402379896,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43777271689, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 982677073, 1164413217, 0, 0, 0,
  0, 0, 2844206161, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413219, 0,
  0, 0, 0, 0, 2837931283, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2736088868
]⟩

private def group59_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095909463, group59_pathWords2, 3, [0, 2, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group59_pathWords2.checked 17902095909463 = true from checked_of_cells (cells := group59_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, some w499, none, some w464, none, none,
  some w26, some w2, none, some w600, none, some w549, none, some w50, none, none, none, some w476,
  none, some w458, none, some w279, none, some w56, none, none, none, none, some w27, some w4404,
  none, some w3434, none, some w580, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w4028, none, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w291, some w14, some w2493, some w1572, some w2754,
  some w1299, some w1037, none, none, some w950, some w51, some w15, none, some w1270, none, some w124, some w88,
  none, none, none, some w134, some w767, some w3976, some w1166, some w5018, some w123, some w176, none, none,
  none, none, some w787, some w82, some w6914, some w407, some w1116, some w920, none, none, none, none,
  none, some w146, some w86, some w6476, none, some w929, none, none, none, none, none, none,
  some w159, some w90, some w774, some w943, none, none, none, none, none, none, none, some w5557,
  some w113, some w838, none, none, none, none, none, none, none, none, some w6154, some w114,
  none, none, none, none, none, none, none, none, none, some w5859, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2143, none, some w1738, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w12650
]
private def group59_pathWords3 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 591147787585, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 444690797650, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 434884807075, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 434455028500,
  0, 581517812500, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 580519138390, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611505, 23211909921, 27153439281, 32373941569, 36344863281,
  41391973697, 45507564081, 0, 0, 13226113170, 18630613554, 23211909906, 0, 32373937234,
  0, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22567946659, 27792659475,
  31763540387, 36816966675, 40926265635, 45507564051, 0, 0, 0, 0, 23211877140,
  27793175060, 31761998612, 36946736724, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 36282446149, 0, 45507293509, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946658599, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 41390723704, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776304937, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309165654, 0, 2837648470, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736018040
]⟩

private def group59_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095909519, group59_pathWords3, 3, [5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group59_pathWords3.checked 17902095909519 = true from checked_of_cells (cells := group59_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, some w464, none, none,
  some w26, some w2, none, some w477, none, some w549, none, some w50, none, none, none, none,
  none, some w458, none, some w279, none, some w56, none, none, none, none, some w27, some w2831,
  none, some w2774, none, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w4028, none, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3522, some w6885, some w1443, some w14, some w1688, none, some w1575,
  some w1299, some w141, none, none, some w950, some w51, some w15, none, some w851, none, some w124, some w142,
  none, none, none, some w134, some w767, some w3152, some w1166, some w5018, some w123, some w5590, none, none,
  none, none, some w3652, some w82, some w3060, some w27914, some w684, some w29748, none, none, none, none,
  none, some w992, some w86, some w6476, none, some w929, none, none, none, none, none, none,
  some w1022, some w90, some w774, some w1195, none, none, none, none, none, none, none, some w3539,
  some w113, some w838, none, none, none, none, none, none, none, none, some w3851, some w1485,
  none, none, none, none, none, none, none, none, none, some w5859, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17350, none, some w4971, none, some w6075,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w24259, none, some w3055, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w10068
]
private def group59_pathWords4 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 444690813970, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 434774766100,
  0, 591150871060, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 580519138390, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10613306689, 15722833217, 18583488289, 23211909921, 27173422881, 0, 36946929441,
  41391973697, 45507564321, 0, 0, 13226113170, 18630613554, 23211909906, 0, 32373953554,
  0, 40926265650, 45507564306, 0, 0, 0, 18630611475, 22567946659, 27792643155,
  31763540387, 36816966675, 40926265635, 45406901267, 0, 0, 0, 0, 22457905684,
  27793175060, 31763108372, 36816966420, 40926261780, 45406901012, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36282446149, 0, 45507293509, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 40921928790, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36946919719, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 41394901624, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776304937, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1698337300, 0, 2271556116, 0, 2740351508, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2267652950, 0, 2844205910, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2740195960
]⟩

private def group59_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095909647, group59_pathWords4, 3, [3, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 53
  validPaths := (show group59_pathWords4.checked 17902095909647 = true from checked_of_cells (cells := group59_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, some w464, none, none,
  some w26, some w2, some w730, some w636, none, some w549, none, some w50, none, none, none, some w1952,
  none, some w458, none, some w279, none, some w56, none, none, none, none, some w27, none,
  some w401, some w19630, none, some w2570, none, none, none, none, none, some w31, none, some w3436,
  none, some w2775, none, none, none, none, none, none, some w34, some w4028, none, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6885, some w291, some w14, none, none, none,
  some w1299, none, none, none, some w950, some w1540, some w15, none, some w1312, none, some w124, some w88,
  none, none, none, some w134, some w2666, none, some w1166, some w5018, some w123, some w5590, none, none,
  none, none, some w787, some w82, some w4153, some w5276, some w3544, some w4382, none, none, none, none,
  none, some w992, some w86, some w6476, some w5851, some w929, none, none, none, none, none, none,
  some w1022, some w90, some w774, some w943, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w5859, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w9989, none, some w1686, none, some w4979, none, none,
  none, none, none, none, none, some w24258, none, some w7837, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4555
]
private def group59_pathWords5 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 361154255410, 434886056050, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 297982724515, 0, 434884807075, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 580519138900, 0, 728116696660, 0, 0, 0, 0, 0,
  444690800965, 0, 591147786565, 0, 700776407365, 0, 0, 0, 0,
  0, 0, 517983048790, 580519138390, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15722833217, 18630611505, 23211909921, 0, 0, 0,
  41391973697, 0, 0, 0, 13226113170, 17556871730, 23211909906, 0, 31763544722,
  0, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22572140835, 0,
  31763540387, 36816966675, 40926265635, 45406901267, 0, 0, 0, 0, 23211877140,
  27793175060, 32365549140, 36946736660, 40921929300, 43798525460, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36282446149, 41391972677, 45507293509, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776304937, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737040197, 0, 2309169477, 0, 2844205381, 0, 0,
  0, 0, 0, 0, 0, 2267652886, 0, 2844205846, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837649016
]⟩

private def group59_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095910415, group59_pathWords5, 3, [4, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 38
  validPaths := (show group59_pathWords5.checked 17902095910415 = true from checked_of_cells (cells := group59_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, some w182, some w1558, some w148, none, some w11, none, none,
  none, some w2, none, none, some w1117, none, none, none, none, none, none, some w1952,
  some w1252, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w401, some w19630, none, some w2570, none, none, none, none, none, some w4, none, some w5082,
  none, some w1177, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w4202, none, some w4655, none, none,
  none, none, none, none, none, none, some w4430, none, none, none, none, none,
  none, none, none, none, none, some w4434, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w14, none, some w820, some w2123,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, some w1693, none, none,
  none, none, none, some w134, some w6893, some w277, some w7352, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, some w4153, some w7376, some w3544, some w1506, none, none, none, none,
  none, some w87, some w21, some w27661, some w1709, some w1676, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w5568, none, none, none, none, none, none, none, none, none, some w140, some w5288,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17238, some w11074, none, none, none,
  none, some w17880, none, none, none, none, some w9103, none, none, none, none, some w3383,
  none, none, none, none, none, none, none, none, none, some w11186
]
private def group59_pathWords6 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 434906896945, 517983061345, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  0, 0, 0, 0, 0, 297982724515, 361337686435, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 580519138900, 0, 728116696660, 0, 0, 0, 0, 0,
  444690797125, 0, 591146676805, 0, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146669095, 0, 700454283655, 0, 0,
  0, 0, 0, 0, 0, 0, 662253683320, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700454283145,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23211909921, 0, 31763634737, 36946724193,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36946666818, 0, 0, 0, 0, 0, 18630611475, 22592124435, 27181681059,
  32365630995, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32365549140, 36946667300, 40921929300, 45507547940, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36282446181, 40925999685, 45507547717, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390855207, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43778392696,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1117287955, 1450742291,
  0, 0, 0, 0, 2837730835, 0, 0, 0, 0,
  1444129060, 0, 0, 0, 0, 2844221732, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2736157253
]⟩

private def group59_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095910423, group59_pathWords6, 3, [2, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 34
  validPaths := (show group59_pathWords6.checked 17902095910423 = true from checked_of_cells (cells := group59_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w65, some w8001, some w3, none, none, some w634, some w499, none, some w464, none, none,
  some w26, some w2, some w698, some w636, some w793, some w549, none, some w50, none, none, none, none,
  some w609, some w458, none, some w279, none, some w8092, none, none, none, none, some w27, none,
  some w72, some w97, none, some w135, none, none, none, none, none, some w31, none, some w5074,
  none, some w800, none, none, none, none, none, none, some w34, some w4028, none, some w506,
  none, none, none, none, none, none, none, some w6562, none, some w6581, none, none,
  none, none, none, none, none, none, some w7006, some w411, none, none, none, none,
  none, none, none, none, none, some w7011, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1022, some w90, none, some w943, none, none, none, none, none, none, none, some w904,
  none, some w838, none, none, none, none, none, none, none, none, none, some w7418,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2326, some w1866, none, some w1738, none, none, none, none,
  none, none, none, some w1230, none, some w17770, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group59_pathWords7 : PathTable 10 := ⟨#[
  0, 153168078145, 251665737025, 298089816865, 0, 0, 517983069505, 591147787585, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 361107130210, 434886056050, 517982995810, 591146538610,
  0, 728121033010, 0, 0, 0, 0, 361086028195, 434884807075, 0,
  581519354275, 0, 728116909075, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 591146415700, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 581474857285, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 580519138390, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591146538535, 0, 700420860295, 0, 0,
  0, 0, 0, 0, 0, 0, 662251594360, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420859785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 0, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 0, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43776303736,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371046, 2267223126, 0, 2837648470, 0,
  0, 0, 0, 0, 0, 0, 2309165671, 0, 2736018983,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group59_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095911439, group59_pathWords7, 2, [5, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group59_pathWords7.checked 17902095911439 = true from checked_of_cells (cells := group59_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w2305, none, some w3, none, none, none, some w31319, none, some w2707, none, none,
  some w26, some w2, none, some w636, some w422, some w549, none, some w50, none, none, none, none,
  none, some w458, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, some w790, none, none, none, none, none, some w31, none, some w2264,
  none, some w374, none, none, none, none, none, none, some w34, some w4028, none, some w506,
  none, none, none, none, none, none, none, some w2094, none, some w2926, none, none,
  none, none, none, none, none, none, some w2268, some w411, none, none, none, none,
  none, none, none, none, none, some w2269, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6885, some w291, some w14, none, some w3063, none,
  some w5028, none, none, none, some w950, some w51, some w15, none, some w1312, some w607, some w124, some w88,
  none, none, none, some w134, some w2882, none, some w2889, some w5018, some w123, some w5590, none, none,
  none, none, some w787, some w82, some w1643, some w3163, some w1403, some w546, none, none, none, none,
  none, some w992, some w86, some w27913, some w564, some w929, none, none, none, none, none, none,
  some w1022, some w90, some w774, some w943, none, none, none, none, none, none, none, some w904,
  some w4373, some w838, none, none, none, none, none, none, none, none, some w1002, some w3173,
  none, none, none, none, none, none, none, none, none, some w5859, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5775, some w1866, none, some w2329, none, none, none, none,
  none, none, none, some w4118, none, some w12673, none, none, none, none, none, none,
  none, none, none, some w2961
]
private def group59_pathWords8 : PathTable 10 := ⟨#[
  0, 169812911425, 0, 298089816865, 0, 0, 0, 580519159105, 0,
  728116716865, 0, 0, 251665994770, 298089816850, 0, 434886056050, 517983327250, 591146538610,
  0, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 728116573780, 0, 0, 0, 0, 0,
  444690800965, 0, 591151964485, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 580519138390, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591151841575, 0, 701778438535, 0, 0,
  0, 0, 0, 0, 0, 0, 662336443000, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701778438025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15722833217, 18630611505, 23211909921, 0, 32365569345, 0,
  40921949505, 0, 0, 0, 13226113170, 18630613554, 23211909906, 0, 31763544722,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22568077155, 0,
  32365430115, 36816966675, 40926265635, 45406901267, 0, 0, 0, 0, 23211877140,
  27793175060, 32365426260, 36946997780, 40921806420, 45507555860, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36816957765, 40926126405, 45507293509, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41396027687, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43861152376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776304937, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2022839382, 2267223126, 0, 2844205366, 0,
  0, 0, 0, 0, 0, 0, 2300659047, 0, 2741322023,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837526136
]⟩

private def group59_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095913487, group59_pathWords8, 3, [5, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 43
  validPaths := (show group59_pathWords8.checked 17902095913487 = true from checked_of_cells (cells := group59_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w182, none, some w148, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w135, none, none, none, none, none, some w4, some w211, some w1176,
  none, some w1680, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w4144, some w820, some w7906,
  some w79, some w41, none, none, some w17, some w359, some w15, none, none, none, none, none,
  none, none, none, some w134, some w2330, some w277, none, some w324, some w16, some w445, none, none,
  none, none, some w73, some w22, none, some w407, some w343, some w474, none, none, none, none,
  none, some w87, some w21, some w2677, some w2545, some w3069, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w4306, none, none, some w751, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631
]
private def group59_pathWords9 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 434906896945, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146415685, 0, 700391650885, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 26885003825, 31763634737, 36343814705,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 22657143315, 27181681059,
  0, 36344965539, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946736724, 41390601812, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946736709, 41390601797, 43798525509, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416071457, 0, 0,
  2271560241, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637
]⟩

private def group59_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095917591, group59_pathWords9, 3, [0, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group59_pathWords9.checked 17902095917591 = true from checked_of_cells (cells := group59_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, none, some w107, none, some w11, none, none,
  some w26, some w2, some w285, none, none, some w473, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w0, none, none, none, none, some w27, none,
  none, none, none, some w135, none, none, none, none, none, some w31, none, none,
  none, some w6580, none, none, none, none, none, none, some w34, some w3711, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4561, some w691, some w2117, some w14, some w2145, some w820, some w4357,
  some w418, some w41, none, none, some w17, some w51, some w15, some w1035, some w1312, some w246, some w1091, some w88,
  none, none, none, some w134, some w6449, some w5531, some w1166, some w3990, some w16, some w93, none, none,
  none, none, some w4989, some w82, none, some w2294, none, some w2083, none, none, none, none,
  none, some w5253, some w86, some w3839, none, some w739, none, none, none, none, none, none,
  some w5000, some w90, some w761, some w1434, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w3686, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3261, none, some w1738, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25500
]
private def group59_pathWords10 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 0, 591152960545, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 0, 591152960530,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700417935205, 0, 0, 0, 0,
  0, 0, 517983048790, 580803236950, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11177256257, 13581641025, 18630289697, 23211909921, 27181811505, 31763634737, 36813760305,
  41397146657, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793174850, 31763544722,
  36947060034, 41397146642, 45507564562, 0, 0, 0, 18630611475, 23211877395, 27180308595,
  31763540387, 36810544755, 40926265875, 45507564563, 0, 0, 0, 0, 23206728212,
  27793175060, 0, 36810487380, 0, 45400421972, 0, 0, 0, 0,
  0, 27710267717, 32373940549, 36300202309, 0, 45507354949, 0, 0, 0,
  0, 0, 0, 31047423062, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879055657, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268206166, 0, 2837648470, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837713784
]⟩

private def group59_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095974943, group59_pathWords10, 3, [5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group59_pathWords10.checked 17902095974943 = true from checked_of_cells (cells := group59_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w1472, none, some w13, none, none,
  some w26, some w2, some w824, none, none, some w473, none, some w12, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, none, none, some w135, none, none, none, none, none, some w31, none, none,
  none, some w3008, none, none, none, none, none, none, some w34, some w3711, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w2072, some w2117, some w14, some w26717, some w2672, some w5017,
  some w80, some w449, none, none, some w950, some w51, some w15, some w1845, some w1312, some w2977, some w85, some w88,
  none, none, none, some w134, some w6898, some w5531, some w1166, some w3990, some w123, some w93, none, none,
  none, none, some w4989, some w82, none, some w2294, none, some w2083, none, none, none, none,
  none, some w5253, some w86, some w3839, none, some w739, none, none, none, none, none, none,
  some w5000, some w90, some w761, some w1434, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w3686, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1021, none, some w12740, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25475
]
private def group59_pathWords11 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 581519517985, 0,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 0, 0, 591152960530,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 701172909925, 0, 0, 0, 0,
  0, 0, 517983048790, 580803236950, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 14049315105, 18630289697, 23211909921, 27182729505, 31763704097, 36812842305,
  40926266145, 45507564593, 0, 0, 13226113170, 18630613554, 23211909906, 27793175570, 31763544722,
  36344969874, 40926266130, 45507564562, 0, 0, 0, 18630611475, 23211876675, 27180308595,
  31763540387, 36810544755, 40926265635, 45507564563, 0, 0, 0, 0, 23206728212,
  27793175060, 0, 36810487380, 0, 45400421972, 0, 0, 0, 0,
  0, 27710267717, 32373940549, 36300202309, 0, 45507354949, 0, 0, 0,
  0, 0, 0, 31047423062, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879055657, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2271560466, 0, 2844210194, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837529464
]⟩

private def group59_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095974959, group59_pathWords11, 3, [1, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group59_pathWords11.checked 17902095974959 = true from checked_of_cells (cells := group59_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, none, some w107, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1804, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w2072, some w2117, some w14, some w448, some w2672, some w4357,
  some w80, some w41, none, none, some w17, some w51, some w15, none, none, some w246, some w85, some w204,
  none, none, none, some w134, none, none, none, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w2294, none, some w2083, none, none, none, none,
  none, some w87, some w21, none, none, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, some w2549, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, none, some w2532, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group59_pathWords12 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 0, 591152960545, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726406551160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 14049315105, 18630289697, 23211909921, 27793175585, 31763704097, 36813760305,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36947060034, 40926266130, 45507564594, 0, 0, 0, 18630611475, 0, 0,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36810487380, 0, 45400421972, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45400409447, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 0, 2844210209, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group59_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095974967, group59_pathWords12, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group59_pathWords12.checked 17902095974967 = true from checked_of_cells (cells := group59_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, none, none, some w473, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, some w344,
  none, none, none, some w4209, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w3711, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4561, some w691, some w2117, some w14, none, none, some w5017,
  none, some w5589, none, none, some w436, some w51, some w15, some w5804, some w1312, some w3670, some w1091, some w88,
  none, none, none, some w134, none, some w5531, some w1166, some w3990, some w123, some w93, none, none,
  none, none, some w4989, some w82, some w895, some w27900, none, some w29726, none, none, none, none,
  none, some w400, some w86, some w3839, none, some w739, none, none, none, none, none, none,
  some w479, some w18586, some w761, some w3416, none, none, none, none, none, none, none, some w662,
  some w113, some w838, none, none, none, none, none, none, none, none, some w711, some w2506,
  none, none, none, none, none, none, none, none, none, some w3686, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w11039, none, none, none,
  none, some w894, none, some w1418, none, none, none, none, none, none, none, some w1295,
  none, some w2166, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3962
]
private def group59_pathWords13 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 0, 0, 591152960530,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 0, 0, 700776408340, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 580803236950, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11177256257, 13581641025, 18630289697, 23211909921, 0, 0, 36812842305,
  0, 45402776897, 0, 0, 15729124626, 18630613554, 23211909906, 27180365970, 31763544722,
  36947059986, 41397146642, 45507564562, 0, 0, 0, 18630611475, 0, 27180308595,
  31763540387, 36810544755, 40926265635, 45507564563, 0, 0, 0, 0, 23206728212,
  27793175060, 32373940564, 36812842260, 0, 45402776852, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36300202309, 0, 45507354949, 0, 0, 0,
  0, 0, 0, 32373940566, 36300202326, 40922911830, 45507354966, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 45402379896,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879055657, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 827750546, 0, 0, 0,
  0, 2271559986, 0, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 2271559971, 0, 2844222739, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736871032
]⟩

private def group59_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095974991, group59_pathWords13, 3, [1, 2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group59_pathWords13.checked 17902095974991 = true from checked_of_cells (cells := group59_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, none, some w107, none, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w344,
  none, some w3717, none, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w971, none, some w2117, some w14, some w2145, some w820, some w4357,
  some w418, some w41, none, none, some w436, some w51, some w15, none, some w1413, some w3670, none, some w1132,
  none, none, none, some w134, none, some w3528, none, some w2499, some w16, some w1251, none, none,
  none, none, some w73, some w22, some w6117, some w27671, some w6949, some w1131, none, none, none, none,
  none, some w400, some w21, none, none, some w189, none, none, none, none, none, none,
  some w479, some w18586, some w181, some w3416, none, none, none, none, none, none, none, some w662,
  some w35, some w8599, none, none, none, none, none, none, none, none, some w711, some w29733,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, some w149, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w11237
]
private def group59_pathWords14 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  0, 591152959780, 0, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 0, 18630289697, 23211909921, 27181811505, 31763634737, 36813760305,
  41397146657, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 0, 32373937474,
  36947059986, 0, 45507563826, 0, 0, 0, 18630611475, 0, 27792655635,
  0, 36344768931, 40926265875, 45507563811, 0, 0, 0, 0, 23211909924,
  27793174820, 31760558372, 36300202324, 41397145892, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 0, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373940566, 36300202326, 40922850390, 45507354966, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41390589287, 43777272199, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 45403673464,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 1737073441, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209494
]⟩

private def group59_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095974999, group59_pathWords14, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 42
  validPaths := (show group59_pathWords14.checked 17902095974999 = true from checked_of_cells (cells := group59_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, none, some w464, none, none,
  some w26, some w2, none, some w600, none, some w473, none, some w50, none, none, none, some w476,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, some w109,
  none, some w2459, none, some w580, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w3711, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w2117, some w14, some w26812, some w1572, some w1586,
  none, some w1037, none, none, some w950, some w51, some w15, some w5804, some w1270, none, some w1091, some w88,
  none, none, none, some w134, none, some w3976, some w1166, some w3990, some w123, some w176, none, none,
  none, none, some w4989, some w82, some w6914, some w27910, some w5035, some w920, none, none, none, none,
  none, some w146, some w86, some w3839, none, some w739, none, none, none, none, none, none,
  some w159, some w90, some w761, some w1003, none, none, none, none, none, none, none, some w200,
  some w113, some w838, none, none, none, none, none, none, none, none, some w234, some w29740,
  none, none, none, none, none, none, none, none, none, some w3686, none, none,
  none, none, none, none, none, none, none, none, none, some w5203, none, none,
  none, some w149, none, none, none, some w1119, none, none, none, none, none, some w312,
  none, none, none, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2144
]
private def group59_pathWords15 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 444690797650, 0, 591152960530,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  0, 591152960020, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 580803236950, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630289697, 23211909921, 27710268737, 32373941569, 36947060001,
  0, 45507564081, 0, 0, 13226113170, 18630613554, 23211909906, 27180365970, 32373937234,
  0, 41397146642, 45507564562, 0, 0, 0, 18630611475, 0, 27792659475,
  31763540387, 36810544755, 40926265635, 45507564051, 0, 0, 0, 0, 23206728212,
  27793175060, 31761998612, 36814877460, 41397146132, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 36300202309, 0, 45507354949, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 40922911830, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45404656504,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879055657, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 696739137, 0, 0, 0, 1737073441, 0,
  0, 0, 2844222753, 0, 0, 0, 0, 0, 1737073426,
  0, 0, 0, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209750
]⟩

private def group59_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095975055, group59_pathWords15, 3, [0, 1, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group59_pathWords15.checked 17902095975055 = true from checked_of_cells (cells := group59_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, some w477, none, some w473, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, some w2183, none, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w3711, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4561, some w691, some w2117, some w14, some w3153, none, some w1421,
  none, some w141, none, none, some w950, some w51, some w15, some w5804, some w851, none, some w1091, some w142,
  none, none, none, some w134, none, some w3152, some w1166, some w3990, some w123, some w93, none, none,
  none, none, some w4989, some w82, some w3060, some w2294, some w684, some w1276, none, none, none, none,
  none, some w5253, some w86, some w3839, none, some w739, none, none, none, none, none, none,
  some w5000, some w90, some w761, some w1434, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w15443,
  none, none, none, none, none, none, none, none, none, some w3686, none, none,
  none, none, none, none, none, none, none, none, none, some w9089, none, some w9967,
  none, none, none, none, none, some w2437, none, none, none, some w17258, none, none,
  none, none, none, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3138
]
private def group59_pathWords16 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 444690813970, 0, 591152960530,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 581518922260, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 580803236950, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11177256257, 13581641025, 18630289697, 23211909921, 27792651585, 0, 36344932641,
  0, 45507564321, 0, 0, 13226113170, 18630613554, 23211909906, 27180365970, 32373953554,
  0, 41397146642, 45507564306, 0, 0, 0, 18630611475, 0, 27792643155,
  31763540387, 36810544755, 40926265635, 45507564563, 0, 0, 0, 0, 23206728212,
  27793175060, 31763108372, 36810487380, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27710267717, 32373940549, 36300202309, 0, 45507354949, 0, 0, 0,
  0, 0, 0, 31047423062, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 45400478584,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879055657, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 696739121, 0, 1161267489, 0, 0, 0,
  0, 0, 2844222769, 0, 0, 0, 1164393106, 0, 0,
  0, 0, 0, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844209684
]⟩

private def group59_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095975183, group59_pathWords16, 3, [0, 1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group59_pathWords16.checked 17902095975183 = true from checked_of_cells (cells := group59_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, some w730, none, none, some w473, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  some w401, some w13364, none, some w3741, none, none, none, none, none, some w31, none, none,
  none, some w2775, none, none, none, none, none, none, some w34, some w3711, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4561, some w691, some w2117, some w14, none, none, some w5017,
  none, some w5589, none, none, some w950, some w1540, some w15, some w5804, some w1312, none, some w1091, some w88,
  none, none, none, some w134, some w2666, some w5531, some w1166, some w3990, some w123, some w93, none, none,
  none, none, some w4989, some w82, some w15065, some w1109, some w6491, some w4382, none, none, none, none,
  none, some w5253, some w86, some w3839, none, some w739, none, none, none, none, none, none,
  some w5000, some w90, some w761, some w1434, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w3686, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w11054, some w829, none,
  none, none, none, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6389, none, none, none, none, some w3138,
  none, none, none, none, none, none, none, none, none, some w4761
]
private def group59_pathWords17 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 361154255410, 0, 0, 591152960530,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 580803237460, 0, 728117679700, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700776407365, 0, 0, 0, 0,
  0, 0, 517983048790, 580803236950, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11177256257, 13581641025, 18630289697, 23211909921, 0, 0, 36812842305,
  0, 45402776897, 0, 0, 13226113170, 17556871730, 23211909906, 27180365970, 31763544722,
  0, 41397146642, 45507564562, 0, 0, 0, 18630611475, 22572140835, 27180308595,
  31763540387, 36810544755, 40926265635, 45507564563, 0, 0, 0, 0, 23206728212,
  27793175060, 31047423572, 36946712148, 40922912340, 43798525460, 0, 0, 0, 0,
  0, 27710267717, 32373940549, 36300202309, 0, 45507354949, 0, 0, 0,
  0, 0, 0, 31047423062, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879055657, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1163999890, 1450744370, 0,
  0, 0, 0, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742292, 0, 0, 0, 0, 2844209684, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844209477
]⟩

private def group59_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095975951, group59_pathWords17, 3, [1, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group59_pathWords17.checked 17902095975951 = true from checked_of_cells (cells := group59_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, none, some w1558, some w107, none, some w11, none, none,
  none, some w2, none, none, some w1117, none, none, some w8093, none, none, none, none,
  some w1252, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w401, some w13364, none, some w3741, none, none, none, none, none, some w4, none, some w7474,
  none, some w1177, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w4655, none, none,
  none, none, none, none, none, none, some w8, some w32794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2117, none, none, some w820, some w4357,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w15065, some w9325, none, some w1506, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w27907,
  none, some w29736, none, none, none, none, none, none, none, none, none, some w37,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, some w12549, some w751, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, some w24260, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2527, none, some w351, none, none, none, none, none, none,
  none, none, none, some w4555
]
private def group59_pathWords18 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 0, 517983061345, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  0, 728117634370, 0, 0, 0, 0, 361337686435, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 580803237460, 0, 728117679700, 0, 0, 0, 0, 0,
  444690797125, 0, 591152943685, 0, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700454283655, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726459093880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630289697, 0, 0, 31763634737, 36813760305,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 31047423572, 36947058980, 0, 45507547940, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36813758775, 0, 45403693367, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 2022851937,
  2271560241, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 2268206676, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309169511, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837649016
]⟩

private def group59_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095975959, group59_pathWords18, 2, [0, 3, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group59_pathWords18.checked 17902095975959 = true from checked_of_cells (cells := group59_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, some w31330, none, some w4441, none, none,
  some w26, some w2, some w698, none, some w793, some w473, none, some w50, none, none, none, none,
  some w609, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  some w72, none, none, some w705, none, none, none, none, none, some w31, none, some w3313,
  none, some w800, none, none, none, none, none, none, some w34, some w3711, none, some w457,
  none, none, none, none, none, none, none, some w39, none, some w6581, none, none,
  none, none, none, none, none, none, some w47, some w32799, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4561, some w26001, some w2117, some w14, none, some w27082, some w1067,
  some w6146, some w5589, none, none, some w950, some w51, some w15, some w5804, some w1312, some w1273, some w1091, some w88,
  none, none, none, some w134, none, some w5531, some w7353, some w3990, some w123, some w93, none, none,
  none, none, some w4989, some w82, some w582, some w5020, some w1239, some w1451, none, none, none, none,
  none, some w5253, some w86, some w3839, some w5852, some w739, none, none, none, none, none, none,
  some w5000, some w90, some w761, some w1434, none, none, none, none, none, none, none, some w27911,
  some w113, some w29742, none, none, none, none, none, none, none, none, some w28295, some w114,
  none, none, none, none, none, none, none, none, none, some w3686, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1966, some w1141, none, none, none, none, none, none, none, none,
  none, some w12651
]
private def group59_pathWords19 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 580803257665, 0,
  728117699905, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 591152960530,
  0, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 728117618260, 0, 0, 0, 0, 0,
  444690800965, 0, 591152947525, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 580803236950, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700420860295, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726492517240, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11177256257, 14907761985, 18630289697, 23211909921, 0, 31047443777, 36946732353,
  40922932545, 45402776897, 0, 0, 13226113170, 18630613554, 23211909906, 27180365970, 31763544722,
  36946658658, 41397146642, 45507564562, 0, 0, 0, 18630611475, 0, 27180308595,
  32365761555, 36810544755, 40926265635, 45507564563, 0, 0, 0, 0, 23206728212,
  27793175060, 32373941844, 36947059220, 40922850900, 45507552020, 0, 0, 0, 0,
  0, 27710267717, 32373940549, 36300202309, 41397133637, 45507354949, 0, 0, 0,
  0, 0, 0, 31047423062, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36815847735, 41391572327, 45405782327, 0,
  0, 0, 0, 0, 0, 0, 0, 39297749880, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879055657, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586912376,
  2736019064, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736018985
]⟩

private def group59_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095976975, group59_pathWords19, 3, [7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group59_pathWords19.checked 17902095976975 = true from checked_of_cells (cells := group59_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, none, some w422, some w473, none, some w3452, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, none, none, some w135, none, none, none, none, none, some w31, none, some w2310,
  none, some w374, none, none, none, none, none, none, some w34, some w3711, none, some w457,
  none, none, none, none, none, none, none, some w39, none, some w2926, none, none,
  none, none, none, none, none, none, some w47, some w19918, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w18009, some w691, some w7847, some w14, none, some w3063, some w5017,
  none, some w11625, none, none, some w950, some w51, some w15, some w5804, some w1312, some w607, some w4804, some w88,
  none, none, none, some w134, some w2882, some w5531, some w2889, some w3990, some w123, some w93, none, none,
  none, none, some w18189, some w82, some w1643, some w2676, none, some w546, none, none, none, none,
  none, some w18256, some w86, some w3839, some w564, some w739, none, none, none, none, none, none,
  some w5000, some w90, some w761, some w1434, none, none, none, none, none, none, none, some w18663,
  some w113, some w19209, none, none, none, none, none, none, none, none, some w18794, some w114,
  none, none, none, none, none, none, none, none, none, some w3686, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w11119, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2961
]
private def group59_pathWords20 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 0, 517983327250, 591152960530,
  0, 728117957650, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 581492613445, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 580803236950, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 701778438535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726407668600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147633985, 13581641025, 18626349345, 23211909921, 0, 32365569345, 36812842305,
  0, 45507372353, 0, 0, 13226113170, 18630613554, 23211909906, 27180365970, 31763544722,
  36946990098, 40923190290, 45507564562, 0, 0, 0, 18630611475, 22568077155, 27180308595,
  32365430115, 36810544755, 40926265635, 45507564563, 0, 0, 0, 0, 23143682580,
  27793175060, 32365426260, 36343288340, 0, 45507555860, 0, 0, 0, 0,
  0, 26701537605, 32373940549, 36300202309, 40926126405, 45507354949, 0, 0, 0,
  0, 0, 0, 31047423062, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36810544695, 41391572327, 45400479287, 0,
  0, 0, 0, 0, 0, 0, 0, 39212901240, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879055657, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2268484626, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837526136
]⟩

private def group59_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095979023, group59_pathWords20, 3, [1, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group59_pathWords20.checked 17902095979023 = true from checked_of_cells (cells := group59_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, some w107, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, some w211, none,
  none, some w1680, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w2145, some w820, some w2814,
  some w418, some w41, none, none, some w17, some w359, some w15, none, none, some w246, none, none,
  none, none, none, some w134, some w2330, none, none, some w324, some w16, some w445, none, none,
  none, none, some w73, some w22, none, some w2294, none, some w2083, none, none, none, none,
  none, some w87, some w21, some w13009, some w4803, some w189, none, none, none, none, none, none,
  some w321, some w23, some w181, some w1487, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  some w4306, none, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w9980, none, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, some w1539
]
private def group59_pathWords21 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 0, 700391650885, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27181811505, 31763634737, 36947059745,
  41397146657, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 0,
  36947060034, 0, 0, 0, 0, 0, 18630611475, 22657143315, 0,
  0, 36344965539, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36810487380, 0, 45400421972, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36810487365, 40922850405, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 40922850390, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 1416071457, 0, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450420516, 0, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844209733
]⟩

private def group59_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095983127, group59_pathWords21, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group59_pathWords21.checked 17902095983127 = true from checked_of_cells (cells := group59_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, some w845, none, some w473, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, some w311, none, some w135, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w3711, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4561, some w691, some w2117, some w14, none, none, some w5017,
  none, some w5589, none, none, some w950, some w51, some w15, some w5804, some w1312, none, some w1091, some w88,
  none, none, none, some w134, none, some w2746, some w1166, some w3990, some w123, some w93, none, none,
  none, none, some w4989, some w82, none, some w2980, some w928, some w4014, none, none, none, none,
  none, some w5253, some w86, some w3839, none, some w739, none, none, none, none, none, none,
  some w5000, some w90, some w761, some w1434, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w3686, none, none,
  none, none, none, none, none, none, none, none, none, some w5203, none, some w786,
  none, none, none, none, none, some w2664, none, none, none, some w6382, none, none,
  none, none, none, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3138
]
private def group59_pathWords22 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 434890119730, 0, 591152960530,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 580803236950, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11177256257, 13581641025, 18630289697, 23211909921, 0, 0, 36812842305,
  0, 45402776897, 0, 0, 13226113170, 18630613554, 23211909906, 27180365970, 31763544722,
  0, 41397146642, 45507564562, 0, 0, 0, 18630611475, 0, 27180632355,
  31763540387, 36810544755, 40926265635, 45507564563, 0, 0, 0, 0, 23206728212,
  27793175060, 0, 36812453460, 41391584852, 45402388052, 0, 0, 0, 0,
  0, 27710267717, 32373940549, 36300202309, 0, 45507354949, 0, 0, 0,
  0, 0, 0, 31047423062, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879055657, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 696739137, 0, 1164413217, 0, 0, 0,
  0, 0, 2844222785, 0, 0, 0, 1098422834, 0, 0,
  0, 0, 0, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844209684
]⟩

private def group59_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096007695, group59_pathWords22, 3, [0, 1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group59_pathWords22.checked 17902096007695 = true from checked_of_cells (cells := group59_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1370, none, some w107, none, some w11, none, none,
  none, some w2, none, none, none, some w745, none, none, none, none, none, none,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w311, none, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w4857, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w3732, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w5234, some w2117, some w14, some w2145, some w820, some w4357,
  some w418, some w41, none, none, some w17, some w51, some w15, none, none, some w246, some w1694, none,
  none, none, none, some w134, some w1741, some w5532, none, some w4594, some w16, some w4827, none, none,
  none, none, some w73, some w22, none, some w2980, some w928, some w4014, none, none, none, none,
  none, some w87, some w21, some w6139, none, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w1390, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w4012, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w751, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372, none, some w11194, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group59_pathWords23 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434902833265, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 0, 0, 0, 0, 0, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591152620630, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700472181400, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15722632817, 18630289697, 23211909921, 27181811505, 31763634737, 36813760305,
  41397146657, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36947060034, 41390925122, 0, 0, 0, 0, 18630611475, 22583675299, 27181811475,
  0, 36813760275, 40926265875, 45403694867, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36812453460, 41391584852, 45402388052, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947038789, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43779511337, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2271560241, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726, 0, 2742101078, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group59_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096007703, group59_pathWords23, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group59_pathWords23.checked 17902096007703 = true from checked_of_cells (cells := group59_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, some w464, none, none,
  some w26, some w2, none, some w636, none, some w473, none, some w50, none, none, none, none,
  none, some w458, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, some w135, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w2698, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4561, some w6885, some w2117, some w14, none, none, some w5017,
  some w1299, some w5589, none, none, some w950, some w51, some w15, some w5804, some w1312, none, some w1091, some w88,
  none, none, none, some w134, some w767, some w5531, some w1166, some w5018, some w123, some w5590, none, none,
  none, none, some w4989, some w82, none, some w407, some w343, some w2083, none, none, none, none,
  none, some w5253, some w86, some w4166, none, some w739, none, none, none, none, none, none,
  some w5000, some w90, some w761, some w943, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w3686, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, none, some w24366, none, some w9158, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14667, none, some w3138,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group59_pathWords24 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 434886056050, 0, 591152960530,
  0, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591152682070, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11177256257, 15722833217, 18630289697, 23211909921, 0, 0, 36812842305,
  41391973697, 45402776897, 0, 0, 13226113170, 18630613554, 23211909906, 27180365970, 31763544722,
  0, 41397146642, 45507564562, 0, 0, 0, 18630611475, 22567946659, 27180308595,
  31763540387, 36816966675, 40926265635, 45406901267, 0, 0, 0, 0, 23206728212,
  27793175060, 0, 36946736724, 41390601812, 45400421972, 0, 0, 0, 0,
  0, 27710267717, 32373940549, 36947042629, 0, 45507354949, 0, 0, 0,
  0, 0, 0, 31047423062, 36946711638, 40922911830, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879055657, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 0,
  2301060417, 0, 2737268033, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2309190164, 0, 2844209684, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group59_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096040463, group59_pathWords24, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group59_pathWords24.checked 17902096040463 = true from checked_of_cells (cells := group59_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w84, none, some w148, none, some w11, none, none,
  some w26, some w2, some w285, some w83, none, some w453, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w0, none, none, none, none, some w27, none,
  none, none, none, some w135, none, none, none, none, none, some w31, none, some w694,
  none, some w6580, none, none, none, none, none, none, some w34, none, none, some w1254,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w202, some w3149, some w820, none,
  some w79, some w41, none, none, some w17, some w51, some w203, some w692, some w1312, none, some w124, some w88,
  none, none, none, some w134, some w6449, some w1311, some w1166, some w324, some w16, some w93, none, none,
  none, none, some w787, some w82, none, none, none, some w474, none, none, none, none,
  none, some w992, some w86, some w7369, some w1948, some w2217, none, none, none, none, none, none,
  some w1022, some w90, none, some w2082, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2380, none,
  none, none, none, some w4325, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w9160
]
private def group59_pathWords25 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 434991899425, 0, 581519448625, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 434991899410, 0, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 700417935205, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 22675039009, 27186991665, 31763634737, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 31763544722,
  0, 40926265650, 45507564562, 0, 0, 0, 18630611475, 23211877395, 27186991635,
  31763540387, 36344965539, 40926265875, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36812441445, 41391572837, 43774478149, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 0, 43798525014, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1417189938, 0,
  0, 0, 0, 2844213554, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2737407813
]⟩

private def group59_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096106015, group59_pathWords25, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group59_pathWords25.checked 17902096106015 = true from checked_of_cells (cells := group59_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w84, none, some w1472, none, some w13, none, none,
  some w26, some w2, some w824, some w83, none, some w453, none, some w12, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, none, none, some w135, none, none, none, none, none, some w31, none, some w694,
  none, some w3008, none, none, none, none, none, none, some w34, none, none, some w1254,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w2072, some w291, some w202, some w3149, some w2672, none,
  some w80, some w449, none, none, some w950, some w51, some w203, some w1845, some w1312, some w2977, some w85, some w88,
  none, none, none, some w134, some w6898, some w1311, some w1166, none, some w123, some w93, none, none,
  none, none, some w787, some w82, none, none, none, some w474, none, none, none, none,
  none, some w992, some w86, some w7369, some w1948, some w2217, none, none, none, none, none, none,
  some w1022, some w90, none, some w2082, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2380, none,
  none, some w1021, none, some w4557, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1686, none, some w9160, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5789
]
private def group59_pathWords26 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 434991899425, 0, 581519517985, 0,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 434991899410, 0, 581519358610,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 701172909925, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 14049315105, 18630611505, 22675039009, 27186991665, 31763704097, 0,
  40926266145, 45507564593, 0, 0, 13226113170, 18630613554, 22675038994, 27793175570, 31763544722,
  36344969874, 40926266130, 45507564562, 0, 0, 0, 18630611475, 23211876675, 27186991635,
  31763540387, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36812441445, 41391572837, 43774478149, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 0, 43798525014, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1417189938, 0,
  0, 2271560466, 0, 2844214034, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309169477, 0, 2737407813, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837648504
]⟩

private def group59_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096106031, group59_pathWords26, 3, [1, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group59_pathWords26.checked 17902096106031 = true from checked_of_cells (cells := group59_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w84, none, some w1472, none, some w13, none, none,
  none, some w2, none, some w83, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, none, none, some w1254,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1804, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w2072, some w291, some w202, some w448, some w2672, none,
  some w80, some w41, none, none, some w17, some w51, some w203, some w692, none, some w2977, some w85, some w204,
  none, none, none, some w134, none, some w1311, none, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, none, some w474, none, none, none, none,
  none, some w87, some w21, some w1066, some w896, some w2217, none, none, none, none, none, none,
  some w96, some w23, none, some w2082, none, none, none, none, none, none, none, some w115,
  some w35, some w2549, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, some w1813, none, none,
  none, some w149, none, none, none, some w1944, none, none, none, none, none, some w312,
  none, none, none, some w4557, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17873
]
private def group59_pathWords27 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434991899425, 0, 581519517985, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726406551160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 14049315105, 18630611505, 22675039009, 27793175585, 31763704097, 0,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  36344969874, 40926266130, 45507564594, 0, 0, 0, 18630611475, 0, 27186991635,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 41390589797, 43774478149, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43798525014, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45400409447, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 611883569, 0, 0, 0, 1737073441, 0,
  0, 0, 2844214049, 0, 0, 0, 0, 0, 1737073426,
  0, 0, 0, 2844214034, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2837525590
]⟩

private def group59_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096106039, group59_pathWords27, 3, [0, 1, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group59_pathWords27.checked 17902096106039 = true from checked_of_cells (cells := group59_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w84, none, none, none, some w464, none, none,
  some w26, some w2, none, some w83, none, some w453, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, some w344,
  none, some w11719, none, some w4209, none, none, none, none, none, some w31, none, some w694,
  none, none, none, none, none, none, none, none, some w34, some w11718, none, some w32560,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w51, none, some w692, none, some w27676, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w82, none, some w27898, none, some w474, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w90, none, some w2082, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w29717,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3375, none, some w312,
  none, some w894, none, some w17958, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w8396, none, some w6858, none, some w3521,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6407, none, some w25742, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5789
]
private def group59_pathWords28 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 434991899425, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 434991899410, 0, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 591147390580, 0, 700776408340, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147390070, 0, 700776399190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18630613554, 0, 27186993714, 0,
  36311218834, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793175060, 0, 36812445300, 0, 43798525524, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946711638, 0, 43798525014, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45402379384,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1200202514, 0, 1737073426,
  0, 2271559986, 0, 2844214546, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737040660, 0, 2309169492, 0, 2844222740, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309169494, 0, 2844213590, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837648504
]⟩

private def group59_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096106063, group59_pathWords28, 2, [1, 3, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group59_pathWords28.checked 17902096106063 = true from checked_of_cells (cells := group59_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w148, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w4032, none, some w135, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w4201, none, some w1254,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w5231, some w6440, some w291, some w202, some w3149, some w820, some w18588,
  some w79, some w41, none, none, some w17, some w51, some w203, some w692, none, none, none, none,
  none, none, none, some w134, none, some w1311, none, some w324, some w16, some w6188, none, none,
  none, none, some w73, some w22, some w352, some w7378, some w7401, some w474, none, none, none, none,
  none, some w146, some w21, some w1066, some w896, some w2217, none, none, none, none, none, none,
  some w159, some w23, some w8581, some w2082, none, none, none, none, none, none, none, some w5275,
  some w35, none, none, none, none, none, none, none, none, none, some w5281, some w37,
  none, none, none, none, none, none, none, none, none, some w6510, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w8381, some w472, none, some w2661, none, none,
  none, none, none, none, none, some w1787, none, some w631, none, none, none, none,
  none, none, none, none, none, some w2143
]
private def group59_pathWords29 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146407540, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146407030, 0, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10007124529, 15729116449, 18630611505, 22675039009, 27186991665, 31763634737, 36311308849,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 0, 27186991635,
  0, 36344965539, 40926265875, 45507432979, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36946728564, 41390593652, 43798525524, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946724709, 41390589797, 43774478149, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390593142, 43798525014, 0, 0,
  0, 0, 0, 0, 0, 36946650439, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593144, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774199689, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1379571828, 1737073444, 0, 2309165652, 0, 0, 0, 0, 0,
  0, 0, 1737073445, 0, 2309165637, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309165654
]⟩

private def group59_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096106135, group59_pathWords29, 3, [3, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group59_pathWords29.checked 17902096106135 = true from checked_of_cells (cells := group59_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w84, none, none, none, some w464, none, none,
  some w26, some w2, none, some w83, none, some w6564, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, some w2183, none, some w397, none, none, none, none, none, some w31, none, some w694,
  none, none, none, none, none, none, none, none, some w34, some w31332, none, some w11785,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w25876, some w691, some w18135, some w202, some w18317, none, some w12979,
  none, some w1335, none, none, some w950, some w51, some w203, some w692, some w851, none, some w11525, some w1348,
  none, none, none, some w134, some w7857, some w1311, some w1166, some w27896, some w123, some w93, none, none,
  none, none, some w787, some w82, some w3060, some w18661, some w684, some w1276, none, none, none, none,
  none, some w26814, some w86, some w27674, some w1948, some w11626, none, none, none, none, none, none,
  some w27089, some w90, some w13103, some w7997, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w11596,
  none, none, none, none, none, none, none, none, none, some w29318, none, none,
  none, none, none, none, none, none, none, none, none, some w23375, none, none,
  none, some w149, none, none, none, some w17959, none, none, none, none, none, some w312,
  none, none, none, some w10069, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1738
]
private def group59_pathWords30 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 434991899425, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 434991899410, 0, 591150871570,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 581518922260, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 580913832790, 0, 728118666070, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11177125697, 13581641025, 19165063457, 22675039009, 27721443617, 0, 36311378209,
  0, 45507433249, 0, 0, 13226113170, 18630613554, 22675038994, 27186993714, 32373953554,
  0, 41395057682, 45507433234, 0, 0, 0, 18630611475, 23207160227, 27186991635,
  31763540387, 36810552915, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 31763108372, 36810479220, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27717179957, 32373940549, 36307114549, 41391572837, 45507416629, 0, 0, 0,
  0, 0, 0, 31158018902, 36946711638, 40923898710, 45507416918, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 45400413304,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43845632297, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 696730929, 0, 0, 0, 1737073441, 0,
  0, 0, 2844214577, 0, 0, 0, 0, 0, 1737073426,
  0, 0, 0, 2740352018, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2837648470
]⟩

private def group59_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096106255, group59_pathWords30, 3, [0, 1, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group59_pathWords30.checked 17902096106255 = true from checked_of_cells (cells := group59_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w84, none, none, none, some w464, none, none,
  some w26, some w2, some w7442, some w83, none, some w453, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  some w401, none, none, some w135, none, none, none, none, none, some w31, none, some w5620,
  none, some w2775, none, none, none, none, none, none, some w34, none, none, some w1254,
  none, none, none, none, none, none, none, some w5083, none, none, none, none,
  none, none, none, none, none, none, some w5357, some w19919, none, none, none, none,
  none, none, none, none, none, some w5368, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w202, some w3149, none, none,
  none, none, none, none, some w25915, some w1540, some w203, some w18250, some w1312, none, some w124, some w88,
  none, none, none, some w134, some w26440, some w1311, some w1166, none, some w123, some w93, none, none,
  none, none, some w787, some w82, some w4153, some w1109, none, some w4382, none, none, none, none,
  none, some w992, some w86, some w18664, some w9354, some w29720, none, none, none, none, none, none,
  some w1022, some w90, none, some w29283, none, none, none, none, none, none, none, some w27899,
  some w7955, some w29718, none, none, none, none, none, none, none, none, some w28280, some w8603,
  none, none, none, none, none, none, none, none, none, some w15388, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2380, some w312,
  none, none, none, some w4325, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w9989, none, none, none, some w6434, none, none,
  none, none, none, none, none, none, none, some w1738
]
private def group59_pathWords31 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 434991899425, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 369710635570, 434991899410, 0, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 591147394885, 0, 700776407365, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 591147394375, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265287800, 726438139000, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700639954825,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 22675039009, 27186991665, 0, 0,
  0, 0, 0, 0, 13259536530, 17556871730, 22675038994, 26113251890, 31763544722,
  0, 40926265650, 45507564562, 0, 0, 0, 18630611475, 23106914595, 27186991635,
  31763540387, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 32365549140, 36946712148, 0, 43798525460, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36812449605, 41391580997, 45402384197, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 0, 43798524950, 0, 0,
  0, 0, 0, 0, 0, 36812449095, 41391580487, 45402383687, 0,
  0, 0, 0, 0, 0, 0, 0, 39243371640, 43789997176,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43778393993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1417189938, 1737073426,
  0, 0, 0, 2844213554, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737040197, 0, 0, 0, 2844221765, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2837648470
]⟩

private def group59_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096107023, group59_pathWords31, 3, [1, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group59_pathWords31.checked 17902096107023 = true from checked_of_cells (cells := group59_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, some w84, some w1558, some w148, none, some w11, none, none,
  some w8662, some w2, some w11646, some w83, some w1117, some w31340, none, some w9508, none, none, none, none,
  some w13295, none, none, some w31339, none, some w0, none, none, none, none, some w7, none,
  some w401, none, none, some w135, none, none, none, none, none, some w4, none, some w4410,
  none, some w1177, none, none, none, none, none, none, some w5, none, none, some w1254,
  none, none, none, none, none, none, none, some w5083, none, some w4655, none, none,
  none, none, none, none, none, none, some w5357, some w19919, none, none, none, none,
  none, none, none, none, none, some w5368, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w17, none, some w203, none, none, some w1693, none, some w11627,
  none, none, none, none, some w6893, none, none, some w324, none, some w13260, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w18664, none, some w1676, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w8603,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2202, none, some w2380, none,
  none, some w24267, none, some w2963, none, none, none, none, some w14515, none, none, some w1223,
  none, some w6085, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, none, some w17782, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17774
]
private def group59_pathWords32 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 434991899425, 517983061345, 581519448625, 0,
  728121033265, 0, 0, 251665864210, 298089816850, 369697064770, 434991899410, 517983003970, 580984584850,
  0, 728118944050, 0, 0, 0, 0, 369673865635, 0, 0,
  580984580515, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 581451813445, 0, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 591147394375, 0, 700454283655, 0, 0,
  0, 0, 0, 0, 0, 0, 662265287800, 726438139000, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700639954825,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15729124674, 0, 22675038994, 0, 0,
  36946666818, 0, 45507434002, 0, 0, 0, 0, 22592124435, 0,
  0, 36344965539, 0, 45507434003, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 36812449605, 0, 45507547717, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43789997176,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070226, 0, 1417189938, 0,
  0, 2269471026, 0, 2844221746, 0, 0, 0, 0, 1417187859,
  0, 0, 2271560211, 0, 2844213779, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 0, 2736875333, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736149624
]⟩

private def group59_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096107031, group59_pathWords32, 2, [1, 2, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group59_pathWords32.checked 17902096107031 = true from checked_of_cells (cells := group59_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w658, some w740, some w3, some w11647, some w84, some w634, some w15628, none, some w4867, none, none,
  some w26, some w2, some w698, some w83, some w793, some w453, none, some w50, none, none, none, none,
  some w8007, none, none, some w279, none, some w741, none, none, none, none, some w27, none,
  some w72, none, none, some w135, none, none, none, none, none, some w31, none, some w5074,
  none, some w800, none, none, none, none, none, none, some w34, none, none, some w1254,
  none, none, none, none, none, none, none, some w186, none, some w6581, none, none,
  none, none, none, none, none, none, some w429, some w411, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w3142, none, some w203, none, none, some w1273, none, some w88,
  none, none, none, none, some w26445, none, none, some w15162, none, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4358, none, some w1359, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1769,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4532, none, some w2380, none,
  none, some w894, none, some w4325, none, none, none, none, some w14515, none, none, some w24268,
  none, some w2115, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1686, none, some w10060, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5789
]
private def group59_pathWords33 : PathTable 10 := ⟨#[
  0, 164625947185, 251665864225, 298089816865, 369965500225, 434991899425, 517983069505, 580984674865, 0,
  728118944305, 0, 0, 251665994770, 298089816850, 361107130210, 434991899410, 517982995810, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 369925523875, 0, 0,
  581519354275, 0, 728118944275, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 581474857285, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 700420860295, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15729116514, 0, 22675038994, 0, 0,
  36946658658, 0, 45507564562, 0, 0, 0, 0, 23128994835, 0,
  0, 36311542179, 0, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 36946732869, 0, 45507551557, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43774268536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983069714, 0, 1417189938, 0,
  0, 2271559986, 0, 2844213554, 0, 0, 0, 0, 1417187859,
  0, 0, 2269471251, 0, 2844221971, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309169477, 0, 2735892293, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837648504
]⟩

private def group59_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096108047, group59_pathWords33, 2, [1, 2, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group59_pathWords33.checked 17902096108047 = true from checked_of_cells (cells := group59_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w84, none, some w15629, none, some w208, none, none,
  some w26, some w2, some w4836, some w83, some w422, some w453, none, some w207, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, none, none, some w135, none, none, none, none, none, some w31, none, some w2310,
  none, some w374, none, none, none, none, none, none, some w34, none, none, some w1254,
  none, none, none, none, none, none, none, some w39, none, some w2926, none, none,
  none, none, none, none, none, none, some w47, some w15740, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w14873, some w14883, some w291, some w202, some w3149, some w15068, none,
  some w1646, some w8641, none, none, some w950, some w51, some w203, some w5529, some w1312, some w607, some w1621, some w88,
  none, none, none, some w134, some w2882, some w1311, some w2889, none, some w123, some w93, none, none,
  none, none, some w787, some w82, some w1643, some w2676, none, some w546, none, none, none, none,
  none, some w992, some w86, some w18662, some w564, some w1274, none, none, none, none, none, none,
  some w1022, some w18587, none, some w10366, none, none, none, none, none, none, none, some w15206,
  some w113, some w15442, none, none, none, none, none, none, none, none, some w15256, some w15445,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17509, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5789
]
private def group59_pathWords34 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 434991899425, 0, 580984744225, 0,
  728118944545, 0, 0, 251665994770, 298089816850, 370350257170, 434991899410, 517983327250, 581519358610,
  0, 728118944530, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 581492613445, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 701778438535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726406681720, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147695665, 14584088865, 18630611505, 22675039009, 27186991665, 31228930337, 0,
  40924177185, 45507434033, 0, 0, 13226113170, 18630613554, 22675038994, 26752873490, 31763544722,
  36946990098, 40924177170, 45507564562, 0, 0, 0, 18630611475, 22568077155, 27186991635,
  32365430115, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 32365426260, 36343288340, 0, 45507555860, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36810483525, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32365548630, 36307114550, 0, 45507416630, 0, 0,
  0, 0, 0, 0, 0, 36810483015, 41391572327, 45400417607, 0,
  0, 0, 0, 0, 0, 0, 0, 39211914360, 45402707064,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2269471506, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837648504
]⟩

private def group59_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096110095, group59_pathWords34, 3, [1, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group59_pathWords34.checked 17902096110095 = true from checked_of_cells (cells := group59_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w915, some w84, some w59, some w15629, none, some w208, none, none,
  none, some w2, none, some w83, none, none, none, some w207, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, none, some w127,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w1254,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w15740, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w14873, some w14883, some w291, some w202, some w3389, some w15068, some w188,
  some w1646, some w41, none, none, some w17, some w51, some w203, some w692, some w254, some w27679, some w1621, some w3692,
  none, none, none, some w134, none, some w1311, none, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1643, none, none, some w165, none, none, none, none,
  none, some w87, some w21, some w1872, some w160, some w475, none, none, none, none, none, none,
  some w96, some w23, none, some w1923, none, none, none, none, none, none, none, some w15206,
  some w35, some w15442, none, none, none, none, none, none, none, none, some w15256, some w15445,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w12486, none, none, some w4751, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2429, none, some w25493, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2961
]
private def group59_pathWords35 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370350257185, 434991899425, 517983327265, 580984744225, 0,
  728118944545, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728118944530, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726406681720, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147695665, 14584088865, 18630611505, 22675039009, 26752873505, 31228930337, 36946990113,
  40924177185, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 32373957954,
  36311546514, 40924177170, 45507434034, 0, 0, 0, 18630611475, 0, 27186991635,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32365426260, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36343288389, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 45507420470, 0, 0,
  0, 0, 0, 0, 0, 36810483015, 41390589287, 45400417607, 0,
  0, 0, 0, 0, 0, 0, 0, 39211914360, 45402707064,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1417187889, 0, 0,
  2269471521, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2271416901, 0, 2837669701, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837526136
]⟩

private def group59_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096110103, group59_pathWords35, 3, [0, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 43
  validPaths := (show group59_pathWords35.checked 17902096110103 = true from checked_of_cells (cells := group59_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1362, some w84, none, some w148, none, some w11, none, none,
  none, some w2, some w1361, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, some w211, some w127,
  none, some w1680, none, none, none, none, none, none, some w5, none, none, some w1254,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w202, some w2387, some w820, some w7906,
  some w79, some w41, none, none, some w17, some w359, some w203, some w2386, none, none, none, none,
  none, none, none, some w134, some w11296, some w1311, none, some w324, some w16, some w445, none, none,
  none, none, some w73, some w22, none, none, none, some w474, none, none, none, none,
  none, some w87, some w21, some w871, some w896, some w3069, none, none, none, none, none, none,
  some w321, some w23, none, some w13169, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w12491, none, none, some w751, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631
]
private def group59_pathWords36 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370567389985, 434991899425, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 370567389970, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146403685, 0, 700391650885, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 22675039009, 26970006305, 31763634737, 36343814705,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 22675038994, 26970006290, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 23160459795, 27186991635,
  0, 36344965539, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650213, 41390589797, 43798525509, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 43774478150, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1447528737, 0, 0,
  2271560241, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637
]⟩

private def group59_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096114199, group59_pathWords36, 3, [0, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group59_pathWords36.checked 17902096114199 = true from checked_of_cells (cells := group59_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w148, none, some w11, none, none,
  none, some w2, none, some w83, none, some w745, none, none, none, none, none, none,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w311, none, some w135, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w3564, none, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w3732, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w5234, some w291, some w202, some w3149, some w820, none,
  some w79, some w41, none, none, some w17, some w51, some w203, some w692, none, none, some w1694, none,
  none, none, none, some w134, some w1741, some w1311, none, some w4594, some w16, some w4827, none, none,
  none, none, some w73, some w22, none, some w2980, some w928, some w4014, none, none, none, none,
  none, some w87, some w21, some w5263, some w896, some w1241, none, none, none, none, none, none,
  some w96, some w23, some w1200, some w1390, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w4012, none, none,
  none, none, none, none, none, none, none, none, none, none, some w7762, none,
  none, some w149, none, none, none, some w3818, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14539, none, none,
  none, some w6085, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12657
]
private def group59_pathWords37 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 591146739010,
  0, 0, 0, 0, 0, 0, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 580150436950, 0, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700472181400, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15722632817, 18630611505, 22675039009, 27186991665, 31763634737, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  0, 41390925122, 0, 0, 0, 0, 18630611475, 22583675299, 27186991635,
  0, 36813760275, 40926265875, 45403694867, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36812453460, 41391584852, 45402388052, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36259402309, 41390589797, 45507228229, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40920884310, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43779511337, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983069729, 0, 0, 1737073441, 0,
  0, 0, 2844213809, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1699186979, 0, 0, 0, 2844213779, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2736878678
]⟩

private def group59_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096138775, group59_pathWords37, 3, [0, 2, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group59_pathWords37.checked 17902096138775 = true from checked_of_cells (cells := group59_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w84, none, some w499, none, some w464, none, none,
  some w26, some w2, none, some w83, none, some w549, none, some w50, none, none, none, none,
  none, some w458, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, some w135, none, none, none, none, none, some w31, none, some w694,
  none, none, none, none, none, none, none, none, some w34, some w4028, none, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6885, some w291, some w202, some w3149, none, none,
  some w1299, none, none, none, some w950, some w51, some w203, some w692, some w1312, none, some w124, some w88,
  none, none, none, some w134, some w7857, some w1311, some w1166, some w5018, some w123, some w5590, none, none,
  none, none, some w787, some w82, none, some w407, some w343, some w474, none, none, none, none,
  none, some w992, some w86, some w6476, some w1948, some w929, none, none, none, none, none, none,
  some w1022, some w90, some w774, some w943, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w5859, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14539, none, some w1295,
  none, some w8463, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1866, none, some w1738, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5789
]
private def group59_pathWords38 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 434991899425, 0, 591147787585, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 434991899410, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 580519138390, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15722833217, 18630611505, 22675039009, 27186991665, 0, 0,
  41391973697, 0, 0, 0, 13226113170, 18630613554, 22675038994, 27186993714, 31763544722,
  0, 40926265650, 45507564562, 0, 0, 0, 18630611475, 23207160227, 27186991635,
  31763540387, 36816966675, 40926265635, 45406901267, 0, 0, 0, 0, 23211877140,
  27793175060, 0, 36946736724, 41390601812, 43798525524, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36282446149, 41391572837, 45507293509, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776304937, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1699186979, 0, 2271559971, 0, 2844213539, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2267223126, 0, 2837648470, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837648504
]⟩

private def group59_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096171535, group59_pathWords38, 3, [2, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 46
  validPaths := (show group59_pathWords38.checked 17902096171535 = true from checked_of_cells (cells := group59_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w84, none, none, none, some w464, none, none,
  some w26, some w2, none, some w83, none, some w473, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, none, none, some w135, none, none, none, none, none, some w31, none, some w694,
  none, none, none, none, none, none, none, none, some w34, some w3711, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4561, some w691, some w2117, some w202, some w10140, none, some w5017,
  none, some w5589, none, none, some w950, some w51, some w203, some w692, some w1312, none, some w1091, some w88,
  none, none, none, some w134, some w7857, some w1311, some w1166, some w3990, some w123, some w93, none, none,
  none, none, some w4989, some w82, none, some w2294, none, some w2083, none, none, none, none,
  none, some w5253, some w86, some w3839, some w1948, some w739, none, none, none, none, none, none,
  some w5000, some w90, some w761, some w1434, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w3686, none, none,
  none, none, none, none, none, none, none, none, none, some w5203, none, none,
  none, some w149, none, none, none, some w2664, none, none, none, none, none, some w312,
  none, none, none, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1738
]
private def group59_pathWords39 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 434991899425, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 434991899410, 0, 591152960530,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 580803236950, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11177256257, 13581641025, 18630289697, 22675039009, 27186669857, 0, 36812842305,
  0, 45402776897, 0, 0, 13226113170, 18630613554, 22675038994, 27186993714, 31763544722,
  0, 41397146642, 45507564562, 0, 0, 0, 18630611475, 23207160227, 27186991635,
  31763540387, 36810544755, 40926265635, 45507564563, 0, 0, 0, 0, 23206728212,
  27793175060, 0, 36810487380, 0, 45400421972, 0, 0, 0, 0,
  0, 27710267717, 32373940549, 36300202309, 41391572837, 45507354949, 0, 0, 0,
  0, 0, 0, 31047423062, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879055657, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 696739137, 0, 0, 0, 1737073441, 0,
  0, 0, 2844222785, 0, 0, 0, 0, 0, 1737073426,
  0, 0, 0, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2837648470
]⟩

private def group59_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096237071, group59_pathWords39, 3, [0, 1, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group59_pathWords39.checked 17902096237071 = true from checked_of_cells (cells := group59_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w1472, none, some w13, none, none,
  some w26, some w2, some w824, some w11668, none, some w453, none, some w12, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, some w782,
  none, none, none, some w135, none, none, none, none, none, some w31, none, none,
  none, some w3008, none, none, none, none, none, none, some w34, some w906, none, some w32569,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w273, some w15, some w303, none, none, none, some w993,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1582, some w82, none, none, none, some w474, none, none, none, none,
  none, some w992, none, none, none, some w588, none, none, none, none, none, none,
  none, none, none, some w2899, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2242, some w7778, some w312,
  none, none, none, some w2488, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6389, some w9109, none, none, none, some w9161,
  none, none, none, none, none, some w9989, none, none, none, some w4550, none, none,
  none, none, none, none, none, none, none, some w1738
]
private def group59_pathWords40 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 581519517985, 0,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 435815068690, 0, 581519358610,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 701172909925, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 701172909910, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18648507154, 23211909906, 27238441746, 0,
  0, 0, 45507494674, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23498207764,
  27793175060, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27792650565, 0, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 43774478166, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1165531698, 1468637970, 1737073426,
  0, 0, 0, 2844218386, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742292, 1702400532, 0, 0, 0, 2737407828, 0, 0, 0,
  0, 0, 1737040197, 0, 0, 0, 2737407845, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2837648470
]⟩

private def group59_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096368175, group59_pathWords40, 2, [1, 3, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group59_pathWords40.checked 17902096368175 = true from checked_of_cells (cells := group59_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w1606, none, some w1472, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1804, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w414, some w274, some w14, some w302, some w2672, some w27703,
  some w80, some w973, none, none, some w17, some w273, some w15, some w303, none, some w2977, some w85, some w993,
  none, none, none, some w134, none, none, none, some w324, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, none, some w474, none, none, none, none,
  none, some w87, some w21, none, none, some w588, none, none, none, none, none, none,
  some w96, some w23, some w1250, some w2899, none, none, none, none, none, none, none, some w286,
  some w35, some w2549, none, none, none, none, none, none, none, none, some w355, some w29709,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, some w23376, none, some w786,
  none, none, none, none, none, some w1671, none, none, none, some w2242, none, none,
  none, none, none, some w9191, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9161
]
private def group59_pathWords41 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 435815068705, 0, 581519517985, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726406551160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 15729120289, 18648507169, 23211909921, 27238441761, 31763704097, 36327106849,
  40926266145, 45507494689, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  36344969874, 40926266130, 45507494674, 0, 0, 0, 18630611475, 0, 0,
  0, 36344965539, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390589302, 43774478166, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45400409447, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45400409464,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 696734769, 0, 1164413217, 0, 0, 0,
  0, 0, 2844218401, 0, 0, 0, 1165531698, 0, 0,
  0, 0, 0, 2844218418, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2737407828
]⟩

private def group59_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096368183, group59_pathWords41, 3, [0, 1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group59_pathWords41.checked 17902096368183 = true from checked_of_cells (cells := group59_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, none, none, some w453, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, some w782,
  none, none, none, some w4209, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4763, some w691, some w274, some w14, some w302, none, none,
  none, some w15398, none, none, some w1477, some w273, some w15, some w303, some w1312, some w6928, some w124, some w88,
  none, none, none, some w134, none, some w18325, some w1166, some w12980, some w123, some w93, none, none,
  none, none, some w1582, some w82, some w895, none, none, some w29284, none, none, none, none,
  none, some w400, some w86, none, none, some w588, none, none, none, none, none, none,
  some w479, some w90, some w3166, some w2899, none, none, none, none, none, none, none, some w1552,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1745, some w5867,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, some w5203, none, some w786,
  none, none, none, none, none, some w2664, none, none, none, some w2242, none, none,
  none, none, none, some w2488, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3521
]
private def group59_pathWords42 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 0, 0, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 0, 700776408340, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004609, 13581641025, 18648507169, 23211909921, 27238441761, 0, 0,
  0, 43798525249, 0, 0, 15729120274, 18648507154, 23211909906, 27238441746, 31763544722,
  36326947474, 40926265650, 45507564562, 0, 0, 0, 18630611475, 0, 27737008547,
  31763540387, 36326943139, 40926265635, 45507564563, 0, 0, 0, 0, 23498207764,
  27793175060, 32373940564, 0, 0, 43798525204, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 41391572342, 43774478166, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 45402375544,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 696739137, 0, 1164413217, 0, 0, 0,
  0, 0, 2844222785, 0, 0, 0, 1165531698, 0, 0,
  0, 0, 0, 2844218386, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844222740
]⟩

private def group59_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096368207, group59_pathWords42, 3, [0, 1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group59_pathWords42.checked 17902096368207 = true from checked_of_cells (cells := group59_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, none, some w148, none, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w3433, none, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w3444,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w820, some w4590,
  some w79, some w41, none, none, some w436, some w273, some w15, some w303, some w1413, some w2753, none, some w1132,
  none, none, none, some w134, none, some w3528, none, some w2499, some w16, some w333, none, none,
  none, none, some w432, some w22, some w6117, some w27695, some w1225, some w1131, none, none, none, none,
  none, some w400, some w21, none, none, some w588, none, none, none, none, none, none,
  some w479, some w23, some w1250, some w2899, none, none, none, none, none, none, none, some w286,
  some w35, some w8599, none, none, none, none, none, none, none, none, some w355, some w2506,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, some w149, none, none, none, some w1671, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w14854,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14766
]
private def group59_pathWords43 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 581516372260, 0, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 700436355190, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 31763634737, 36327037489,
  40926265905, 45507564577, 0, 0, 15729124626, 18648507154, 23211909906, 27238441746, 32373937474,
  36344773266, 0, 45507563826, 0, 0, 0, 18630611475, 0, 27792655635,
  0, 36344768931, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 31760558372, 36323961124, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 41390589302, 43774478166, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 43777272199, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45402379896,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 1737073441, 0,
  0, 0, 2844218401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844217636, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2737407830
]⟩

private def group59_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096368215, group59_pathWords43, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 43
  validPaths := (show group59_pathWords43.checked 17902096368215 = true from checked_of_cells (cells := group59_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, none, some w464, none, none,
  some w26, some w2, none, some w600, none, some w453, none, some w50, none, none, none, some w476,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, some w782,
  none, some w3434, none, some w580, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, none, some w4208,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w273, none, some w303, none, some w6928, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w82, none, some w27696, none, some w920, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w90, none, some w2899, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w5867,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2242, none, some w312,
  none, some w894, none, some w2488, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9109, none, some w3379, none, some w10100,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2143, none, some w1738, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5502
]
private def group59_pathWords44 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 444690797650, 0, 581519358610,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 581517812500, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 700420626550, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18648507154, 0, 27238441746, 0,
  36326947474, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793175060, 0, 36325401364, 0, 45507564052, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946711638, 0, 43774478166, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45402375544,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1165531698, 0, 1737073426,
  0, 2271559986, 0, 2844218386, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1702400532, 0, 2271552276, 0, 2844217876, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309165654, 0, 2837648470, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736866680
]⟩

private def group59_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096368271, group59_pathWords44, 2, [1, 3, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group59_pathWords44.checked 17902096368271 = true from checked_of_cells (cells := group59_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, some w477, none, some w453, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, some w782,
  none, some w2183, none, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, none, some w3886,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w273, none, some w303, none, some w6928, none, some w142,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w82, none, some w27698, none, some w8642, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w90, none, some w2899, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w5867,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2242, none, some w312,
  none, some w3514, none, some w7838, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9109, none, some w4971, none, some w12743,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6405, none, some w1738, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25472
]
private def group59_pathWords45 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 444690813970, 0, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 581518922260, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 701490174070, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18648507154, 0, 27238441746, 0,
  36326947474, 0, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793175060, 0, 36326511124, 0, 45507490324, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946711638, 0, 43774478166, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45402375544,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1165531698, 0, 1737073426,
  0, 2309182482, 0, 2844218130, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1702400532, 0, 2271556116, 0, 2844218132, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2300777558, 0, 2837648470, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837525880
]⟩

private def group59_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096368399, group59_pathWords45, 2, [1, 3, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group59_pathWords45.checked 17902096368399 = true from checked_of_cells (cells := group59_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, some w730, some w13315, none, some w453, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, some w782,
  some w401, some w13384, none, some w32562, none, none, none, none, none, some w31, none, none,
  none, some w2775, none, none, none, none, none, none, some w34, some w906, none, some w32561,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w273, none, some w303, none, some w6928, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w82, none, some w1109, none, some w4382, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w90, none, some w2899, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w5867,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2242, none, some w312,
  none, some w894, none, some w2488, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9109, none, some w17542, none, some w25746,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6405, none, some w25745, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5502
]
private def group59_pathWords46 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 361154255410, 417777359410, 0, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  517983049300, 591147394900, 0, 700776404500, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700776407365, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 700776403990, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18648507154, 0, 27238441746, 0,
  36326947474, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793175060, 0, 36946712148, 0, 43798525460, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946711638, 0, 43774478166, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45402375544,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1165531698, 0, 1737073426,
  0, 2271559986, 0, 2844218386, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1702400532, 0, 2300778068, 0, 2844218900, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2300777558, 0, 2844218390, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736866680
]⟩

private def group59_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096369167, group59_pathWords46, 2, [1, 3, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group59_pathWords46.checked 17902096369167 = true from checked_of_cells (cells := group59_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w6980, none, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  some w72, some w5080, none, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w820, some w4590,
  some w79, some w41, none, none, some w17, some w273, some w15, some w303, none, none, none, none,
  none, none, none, some w134, some w319, some w8484, none, some w324, some w16, some w333, none, none,
  none, none, some w432, some w22, some w582, some w266, some w10289, some w474, none, none, none, none,
  none, some w87, some w21, some w6483, none, some w588, none, none, none, none, none, none,
  some w96, some w23, some w1250, some w2899, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, some w149, none, some w751, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, some w7797, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140
]
private def group59_pathWords47 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 422072326705, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  517982987860, 591146411860, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 31763634737, 36327037489,
  40926265905, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 22588918179, 26379520419,
  0, 36344965539, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 32373941844, 36946650708, 41390597972, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650741, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390589302, 43774478166, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 1737073441, 0,
  2271560241, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 2309170772, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262
]⟩

private def group59_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096370199, group59_pathWords47, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group59_pathWords47.checked 17902096370199 = true from checked_of_cells (cells := group59_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, some w11659, some w422, some w11722, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, some w782,
  none, some w31353, none, some w10481, none, none, none, none, none, some w31, none, some w2310,
  none, some w374, none, none, none, none, none, none, some w34, some w31350, none, some w11786,
  none, none, none, none, none, none, none, some w39, none, some w2926, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w303, some w1312, some w607, none, some w4627,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w27116, some w90, none, some w13261, none, none, none, none, none, none, none, some w1552,
  none, some w838, none, none, none, none, none, none, none, none, none, some w5867,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  some w23977, some w894, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5775, some w24277, none, some w1738, none, none, none, none,
  none, none, none, some w17540, none, some w17875, none, none, none, none, none, none,
  none, none, none, some w5502
]
private def group59_pathWords48 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 428045980690, 517983327250, 591151977490,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 581267264020, 0, 728120046100, 0, 0, 0, 0, 0,
  444690800965, 0, 581492613445, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 581231090230, 0, 728119906870, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 701778438535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 27238441746, 31763544722,
  36946990098, 0, 45507502866, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 31475276342, 36946711638, 0, 45507494198, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 0, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45402375544,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  1967209106, 2271559986, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2022839382, 2270433846, 0, 2837648470, 0,
  0, 0, 0, 0, 0, 0, 2300777559, 0, 2837648471,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736866680
]⟩

private def group59_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096372239, group59_pathWords48, 2, [1, 5, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group59_pathWords48.checked 17902096372239 = true from checked_of_cells (cells := group59_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w5606, some w59, some w4650, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, some w4663, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, some w185, none, some w4442,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w4345, some w188,
  some w6948, some w4185, none, none, some w17, some w273, some w15, some w303, some w254, some w6934, none, some w4627,
  none, none, none, some w134, none, none, none, some w324, some w16, some w333, none, none,
  none, none, some w432, some w22, some w1643, some w27705, some w6148, some w165, none, none, none, none,
  none, some w87, some w21, some w1872, some w160, some w475, none, none, none, none, none, none,
  some w96, some w27700, some w5565, some w5301, none, none, none, none, none, none, none, some w286,
  some w35, some w3293, none, none, none, none, none, none, none, none, some w355, some w29710,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3510, some w472, none, none, none, some w1051,
  none, none, none, none, none, some w23799, none, none, none, some w4550, none, none,
  none, none, none, none, none, none, none, some w14766
]
private def group59_pathWords49 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 428045980705, 517983327265, 591151977505, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 728120045860, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728119910710, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 32365631025, 36946990113,
  41396163617, 45507502881, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 32373957954,
  36946998594, 0, 45507502866, 0, 0, 0, 18630611475, 0, 0,
  0, 36344965539, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 32365426260, 36329204004, 40925278500, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36343288389, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373941334, 36327037494, 40925143350, 45507494454, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 43861158279, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45400417656,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1468637988, 1737073444, 0, 0, 0, 2844222244, 0, 0, 0,
  0, 0, 1662163061, 0, 0, 0, 2737407845, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2737407830
]⟩

private def group59_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096372247, group59_pathWords49, 3, [3, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group59_pathWords49.checked 17902096372247 = true from checked_of_cells (cells := group59_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w2352, some w1, some w1798, some w137, some w2033, none, some w148, none, some w11, none, none,
  none, some w1797, some w136, some w2032, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, some w135, none, none, none, none, none, some w4, some w211, some w2913,
  none, some w1680, none, none, none, none, none, none, some w5, some w185, none, some w15712,
  none, none, none, none, none, none, none, some w2457, none, none, none, none,
  none, none, none, none, none, none, some w2563, none, none, none, none, none,
  none, none, none, none, none, some w2567, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w820, some w4590,
  some w79, some w41, none, none, some w17, some w273, some w15, some w303, none, none, none, none,
  none, none, none, some w18124, some w2330, some w18258, none, some w324, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, none, some w474, none, none, none, none,
  none, some w87, some w21, some w871, some w15321, some w3069, none, none, none, none, none, none,
  some w321, some w23, some w1250, some w29285, none, none, none, none, none, none, none, some w286,
  some w6497, none, none, none, none, none, none, none, none, none, some w355, some w6169,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w17274,
  none, some w149, none, none, none, some w1671, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w9161,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14766
]
private def group59_pathWords50 : PathTable 10 := ⟨#[
  0, 156321225265, 251665994785, 302116348705, 362514326305, 430965367585, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 302116348690, 362514326290, 430965367570, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146403445, 0, 700391650885, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 700391650630, 0, 0, 0,
  0, 0, 0, 0, 591146403415, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249432440, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386269065,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 31763634737, 36327037489,
  40926265905, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  0, 0, 0, 0, 0, 0, 18882269715, 22657143315, 26935333395,
  0, 36344965539, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650213, 41390589557, 43798525509, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 41390589302, 43798525254, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589527, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774141816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1180141857, 0, 1737073441, 0,
  0, 0, 2844218401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2737407828, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2737407830
]⟩

private def group59_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096376343, group59_pathWords50, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group59_pathWords50.checked 17902096376343 = true from checked_of_cells (cells := group59_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, some w845, none, some w453, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, some w782,
  none, some w311, none, some w135, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, none, some w2618,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w273, none, some w303, none, some w6928, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w82, none, some w2980, none, some w4014, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w90, none, some w2899, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w5867,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6382, none, some w312,
  none, some w894, none, some w2488, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9109, none, some w12576, none, some w9159,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6405, none, some w1738, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5502
]
private def group59_pathWords51 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 434890119730, 0, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 591147398740, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 700776387670, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18648507154, 0, 27238441746, 0,
  36326947474, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793175060, 0, 36812453460, 0, 45402388052, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946711638, 0, 43774478166, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45402375544,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1098422834, 0, 1737073426,
  0, 2271559986, 0, 2844218386, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1702400532, 0, 2300671572, 0, 2737407764, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2300777558, 0, 2837648470, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736866680
]⟩

private def group59_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096400911, group59_pathWords51, 2, [1, 3, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group59_pathWords51.checked 17902096400911 = true from checked_of_cells (cells := group59_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1370, none, some w148, none, some w11, none, none,
  none, some w2, none, none, none, some w745, none, none, none, none, none, none,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w311, none, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w3564, none, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w3732, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w274, none, some w302, none, some w4590,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w22, none, some w2980, none, some w4014, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w23, none, some w1390, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w37,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, some w149, none, some w751, none, some w1671, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, some w12564, none, some w2740,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2658, none, some w25481, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2018
]
private def group59_pathWords52 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434902833265, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 0, 0, 0, 0, 0, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591147398740, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 580150436950, 0, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700472181400, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18648507169, 0, 27238441761, 0, 36327037489,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793174820, 0, 36812453460, 0, 45402388052, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946650198, 0, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 1737073441, 0,
  2271560241, 0, 2844218401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 2266212644, 0, 2844201764, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2266178646, 0, 2837649238, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883640
]⟩

private def group59_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096400919, group59_pathWords52, 2, [0, 3, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group59_pathWords52.checked 17902096400919 = true from checked_of_cells (cells := group59_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, some w464, none, none,
  some w26, some w2, none, some w636, none, some w549, none, some w50, none, none, none, none,
  none, some w458, none, some w279, none, some w56, none, none, none, none, some w27, some w782,
  none, some w97, none, some w135, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w4028, none, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w273, none, some w303, none, some w5558, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w82, none, some w407, none, some w474, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w90, none, some w943, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w5867,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2242, none, some w312,
  none, some w894, none, some w2488, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9109, none, some w17508, none, some w3054,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1866, none, some w1738, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5502
]
private def group59_pathWords53 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 434886056050, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 591146415700, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 580519138390, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18648507154, 0, 27238441746, 0,
  36946658674, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793175060, 0, 36946736724, 0, 43798525524, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946711638, 0, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45402375544,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1165531698, 0, 1737073426,
  0, 2271559986, 0, 2844218386, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1702400532, 0, 2267652884, 0, 2844205844, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2267223126, 0, 2837648470, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736866680
]⟩

private def group59_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096433679, group59_pathWords53, 2, [1, 3, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group59_pathWords53.checked 17902096433679 = true from checked_of_cells (cells := group59_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w97, none, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w820, some w4590,
  some w79, some w41, none, none, some w17, some w273, some w15, some w303, none, none, none, none,
  none, none, none, some w134, none, some w277, none, some w324, some w16, some w333, none, none,
  none, none, some w432, some w22, none, some w407, some w343, some w474, none, none, none, none,
  none, some w87, some w21, some w284, none, some w588, none, none, none, none, none, none,
  some w96, some w23, some w1250, some w2899, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, some w149, none, some w751, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, some w5494, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140
]
private def group59_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591146415700, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 31763634737, 36327037489,
  40926265905, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 0, 27181681059,
  0, 36344965539, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 36946736724, 41390601812, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390589302, 43774478166, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 1737073441, 0,
  2271560241, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 2309171028, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262
]⟩

private def group59_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096433687, group59_pathWords54, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group59_pathWords54.checked 17902096433687 = true from checked_of_cells (cells := group59_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, none, none, some w473, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, some w782,
  none, none, none, some w135, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w3711, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4561, some w691, some w274, some w14, some w302, none, some w5017,
  none, some w5589, none, none, some w1477, some w273, some w15, some w303, some w1312, some w13043, some w1091, some w88,
  none, none, none, some w134, none, some w5531, some w1166, some w3990, some w123, some w93, none, none,
  none, none, some w1582, some w82, none, some w2294, none, some w2083, none, none, none, none,
  none, some w5253, some w86, some w3839, none, some w739, none, none, none, none, none, none,
  some w5000, some w90, some w761, some w1434, none, none, none, none, none, none, none, some w1552,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1745, some w5867,
  none, none, none, none, none, none, none, none, none, some w3686, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w17211, none, none, none,
  none, some w894, none, some w1418, none, none, none, none, none, none, none, some w1295,
  none, some w5794, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5502
]
private def group59_pathWords55 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 0, 0, 591152960530,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 580803236950, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11177256257, 13581641025, 18648507169, 23211909921, 27238441761, 0, 36812842305,
  0, 45402776897, 0, 0, 15729120274, 18648507154, 23211909906, 27238441746, 31763544722,
  36947055634, 41397146642, 45507564562, 0, 0, 0, 18630611475, 0, 27180308595,
  31763540387, 36810544755, 40926265635, 45507564563, 0, 0, 0, 0, 23498207764,
  27793175060, 0, 36810487380, 0, 45400421972, 0, 0, 0, 0,
  0, 27710267717, 32373940549, 36300202309, 0, 45507354949, 0, 0, 0,
  0, 0, 0, 31047423062, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 45402375544,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879055657, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 826636434, 0, 0, 0,
  0, 2271559986, 0, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 2271559971, 0, 2844218387, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736866680
]⟩

private def group59_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096499215, group59_pathWords55, 3, [1, 2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group59_pathWords55.checked 17902096499215 = true from checked_of_cells (cells := group59_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w84, none, none, none, some w464, none, none,
  some w26, some w2, none, some w83, none, some w453, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, some w782,
  none, none, none, some w135, none, none, none, none, none, some w31, none, some w694,
  none, none, none, none, none, none, none, none, some w34, some w7472, none, some w1254,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4763, some w691, some w274, some w202, some w302, none, none,
  none, some w15398, none, none, some w1477, some w273, some w203, some w303, some w1312, some w6928, some w124, some w88,
  none, none, none, some w134, some w7857, some w1311, some w1166, some w12980, some w123, some w93, none, none,
  none, none, some w1582, some w82, none, none, none, some w474, none, none, none, none,
  none, some w992, some w86, some w7369, some w1948, some w2217, none, none, none, none, none, none,
  some w1022, some w90, some w18956, some w2082, none, none, none, none, none, none, none, some w1552,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1745, some w5867,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, some w894, none, some w2488, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6405, none, some w1738, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5789
]
private def group59_pathWords56 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 434991899425, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 434991899410, 0, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386710, 0, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004609, 13581641025, 18648507169, 22675039009, 27238441761, 0, 0,
  0, 43798525249, 0, 0, 15729120274, 18648507154, 22675038994, 27238441746, 31763544722,
  36326947474, 40926265650, 45507564562, 0, 0, 0, 18630611475, 23207160227, 27186991635,
  31763540387, 36326943139, 40926265635, 45507564563, 0, 0, 0, 0, 23498207764,
  27793175060, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36812441445, 41391572837, 43774478149, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 41391572822, 43798525014, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 45402375544,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 2271559986, 0, 2844218386, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2300777558, 0, 2837648470, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837648504
]⟩

private def group59_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096630287, group59_pathWords56, 3, [1, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group59_pathWords56.checked 17902096630287 = true from checked_of_cells (cells := group59_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w148, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, some w135, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w1560, none, some w1254,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w202, some w302, some w820, some w4590,
  some w79, some w41, none, none, some w17, some w273, some w203, some w303, none, none, none, none,
  none, none, none, some w134, none, some w1311, none, some w324, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, none, some w474, none, none, none, none,
  none, some w87, some w21, some w1066, some w896, some w2217, none, none, none, none, none, none,
  some w96, some w23, some w5567, some w2082, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2110,
  none, some w149, none, none, none, some w1671, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w9161,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w8440
]
private def group59_pathWords57 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403670, 0, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 22675039009, 27238441761, 31763634737, 36327037489,
  40926265905, 45507564577, 0, 0, 15729124674, 18648507154, 22675038994, 27238441746, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 0, 27186991635,
  0, 36344965539, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 41390589797, 43774478149, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390589782, 43798525014, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1200202529, 0, 1737073441, 0,
  0, 0, 2844218401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2737407828, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2735884118
]⟩

private def group59_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096630295, group59_pathWords57, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group59_pathWords57.checked 17902096630295 = true from checked_of_cells (cells := group59_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w2555, some w148, some w1561, some w11, none, none,
  some w26, some w2, some w285, none, some w1111, some w453, some w1396, some w50, none, none, none, some w1490,
  some w30415, none, some w1528, some w279, none, some w0, none, none, none, none, some w27, none,
  none, none, some w598, some w2368, none, none, none, none, none, some w31, none, none,
  some w19797, some w6580, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w3095, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w3007, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, some w1249, some w820, none,
  some w79, some w41, none, none, some w17, some w51, some w15, some w1618, some w1312, none, some w124, some w88,
  none, none, none, some w134, some w6449, some w26841, some w4783, some w324, some w16, some w93, none, none,
  none, none, some w787, some w82, none, none, some w3997, some w1009, none, none, none, none,
  none, some w992, some w86, none, some w1057, some w5047, none, none, none, none, none, none,
  some w1022, some w90, some w28733, some w5291, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5490, none, none, some w1760, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w936
]
private def group59_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 508217764225, 581519448625, 662268372865,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 508217039410, 581519358610,
  662255920450, 728121033010, 0, 0, 0, 298089261475, 371381774755, 0, 508217624995,
  581519354275, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662265427540, 726438278740, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662268118885, 700417935205, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700776007015, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700490077225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 27793175105, 31763634737, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27180702258, 31763544722,
  0, 40926265650, 45507564562, 0, 0, 0, 18630611475, 23211877395, 27784391075,
  31763634195, 36344965539, 40926265875, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 0, 0, 39243511380, 43790136916, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 0, 41391589221, 45402392421, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 41391757430, 43798500438, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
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

private def group59_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902097941023, group59_pathWords58, 3, [1, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group59_pathWords58.checked 17902097941023 = true from checked_of_cells (cells := group59_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w2555, some w1472, some w1561, some w13, none, none,
  none, some w2, none, none, some w7454, none, some w8074, some w12, none, none, none, some w1490,
  none, none, some w1528, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w598, some w2368, none, none, none, none, none, some w4, none, none,
  some w19806, some w32791, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w1610, none, none,
  none, none, none, none, none, none, some w8, some w1804, none, none, none, none,
  none, none, none, none, none, some w10466, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w14, none, none, none,
  some w80, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w73, none, none, none, some w3997, some w1009, none, none, none, none,
  none, none, none, none, some w1057, some w19105, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  some w4117, none, none, none, some w193, some w12667, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w7775, none, none, none, some w9141, some w7284,
  none, none, none, none, none, none, none, none, some w24534, some w8458, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group59_pathWords59 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 508217764225, 581519517985, 662268372865,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 508219267090, 0,
  662303045650, 728121033490, 0, 0, 0, 298089261475, 0, 0, 508217624995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662265427540, 726438278740, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662299576165, 726456698725, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728017028455, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726406551160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701244080425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23211909921, 0, 0, 0,
  40926266145, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909924,
  0, 0, 0, 39243511380, 43790136916, 0, 0, 0, 0,
  0, 0, 0, 0, 41391589221, 43824285541, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 1450742321, 0, 0,
  0, 2557891617, 2739234689, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450709796, 0, 0, 0, 2451076692, 2736289364, 0, 0, 0,
  0, 0, 0, 0, 0, 2452719461, 2843816517, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group59_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902097941047, group59_pathWords59, 2, [0, 3, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group59_pathWords59.checked 17902097941047 = true from checked_of_cells (cells := group59_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, none, some w1111, some w453, none, some w50, none, none, none, some w1490,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, some w344,
  none, none, some w598, some w4209, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w3095, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w691, some w291, some w14, none, none, none,
  none, some w6518, none, none, some w436, some w51, some w15, some w1618, some w8505, some w2753, some w124, some w88,
  none, none, none, some w134, some w3058, none, some w4780, some w2499, some w123, some w93, none, none,
  none, none, some w787, some w82, some w895, none, some w3997, some w1009, none, none, none, none,
  none, some w400, some w86, none, some w1057, some w5047, none, none, none, none, none, none,
  some w479, some w90, none, some w5291, none, none, none, none, none, none, none, some w662,
  some w113, some w29276, none, none, none, none, none, none, none, none, some w711, some w2506,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w9993, some w894, none, some w1641, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17541, none, some w14805, none, none, none, none, none, none,
  none, none, none, some w3962
]
private def group59_pathWords60 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 0, 508217039410, 581519358610,
  0, 728121033010, 0, 0, 0, 298089261475, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 0, 662265427540, 700776408340, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700776007015, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 13581641025, 18630611505, 23211909921, 0, 0, 0,
  0, 43798525521, 0, 0, 15729124626, 18630613554, 23211909906, 27180702258, 31760882226,
  36344773266, 40926265650, 45507564562, 0, 0, 0, 18630611475, 23211354531, 0,
  31763564835, 36344768931, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 32373940564, 0, 39243511380, 43790136916, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 0, 41391589221, 45402392421, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 0, 43798500438, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 43798500711, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 45402379896,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1985222802, 2271559986, 0, 2844222738, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2300777831, 0, 2837648743,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736871032
]⟩

private def group59_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902097941071, group59_pathWords60, 3, [1, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group59_pathWords60.checked 17902097941071 = true from checked_of_cells (cells := group59_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, some w2555, some w148, some w1561, some w11, none, none,
  none, some w2, none, some w661, none, none, some w1396, none, none, none, none, some w1490,
  none, some w30686, some w1528, none, none, some w0, none, none, none, none, some w7, some w344,
  some w15575, some w3433, some w598, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w15688, some w3444,
  none, none, none, none, none, none, none, some w6, none, some w1610, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w3007, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, none, some w4570, some w820, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w22, some w6117, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w479, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, some w149, some w14579, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, some w515, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w24122
]
private def group59_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 508217764225, 581519448625, 662268372865,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  662255920450, 0, 0, 0, 0, 298089261475, 0, 444551408035, 508217624995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  508174115620, 581516372260, 662265427540, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662268352630, 700436355190, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728017028455, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700490077225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 0, 27181427073, 31763634737, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793174820, 31760558372, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 1737073441, 1985227137,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2022846806
]⟩

private def group59_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902097941079, group59_pathWords61, 2, [0, 3, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group59_pathWords61.checked 17902097941079 = true from checked_of_cells (cells := group59_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, none, some w464, none, none,
  some w26, some w2, none, some w600, some w1111, some w453, none, some w50, none, none, none, some w1490,
  none, some w30685, none, some w279, none, some w56, none, none, none, none, some w27, some w109,
  some w15576, some w3434, some w19800, some w580, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w15689, some w4208,
  none, none, none, none, none, none, none, some w39, none, some w3095, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w291, some w14, none, some w1572, some w2754,
  some w18962, some w1037, none, none, some w950, some w51, some w15, some w1618, some w1270, none, some w124, some w88,
  none, none, none, some w134, some w3058, some w3976, some w4780, none, some w123, some w176, none, none,
  none, none, some w787, some w82, some w6914, none, some w1116, some w920, none, none, none, none,
  none, some w146, some w86, none, some w1057, some w5047, none, none, none, none, none, none,
  some w159, some w90, none, some w5291, none, none, none, none, none, none, none, some w200,
  some w113, some w7992, none, none, none, none, none, none, none, none, some w234, some w114,
  none, none, none, none, none, none, none, none, none, some w19083, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  some w9993, none, none, some w25074, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1865, none, none, some w25669, none, none, none, none,
  none, none, none, none, none, some w12719
]
private def group59_pathWords62 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 444690797650, 508217039410, 581519358610,
  0, 728121033010, 0, 0, 0, 298089261475, 0, 444550424995, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  508185712660, 581517812500, 662269491220, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662269335670, 700420626550, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700776007015, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611505, 23211909921, 0, 32373941569, 36344863281,
  41391843201, 45507564081, 0, 0, 13226113170, 18630613554, 23211909906, 27180702258, 32373937234,
  0, 40926265650, 45507564562, 0, 0, 0, 18630611475, 23211354531, 27792659475,
  31763564835, 0, 40926265635, 45507564051, 0, 0, 0, 0, 23211877140,
  27793175060, 31761998612, 0, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 41391589221, 45402392421, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 0, 43798500438, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41391572327, 45501064551, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43780629801, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  1985222802, 0, 0, 2736289362, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371350, 0, 0, 2843816534, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843813223
]⟩

private def group59_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902097941135, group59_pathWords62, 3, [1, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 42
  validPaths := (show group59_pathWords62.checked 17902097941135 = true from checked_of_cells (cells := group59_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group59_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w2555, some w148, some w1561, some w11, none, none,
  none, some w2, none, none, none, none, some w1396, none, none, none, none, some w1490,
  none, none, some w1528, none, none, some w0, none, none, none, none, some w7, some w109,
  none, none, some w8727, some w2368, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w1610, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w3007, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w291, some w14, some w4570, some w820, some w2754,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, none, some w11516, some w2026,
  none, none, none, some w134, some w3058, some w2167, some w4783, some w324, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, none, some w3997, some w8600, none, none, none, none,
  none, some w146, some w21, none, some w1057, some w5047, none, none, none, none, none, none,
  some w159, some w23, none, some w2219, none, none, none, none, none, none, none, some w200,
  some w35, some w7992, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w19083, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, none, none, some w193, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w9141, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2284
]
private def group59_pathWords63 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508217764225, 581519448625, 662268372865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  662255920450, 0, 0, 0, 0, 298089261475, 0, 0, 508217624995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 662255920420, 726438278740, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728017028455, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700490077225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611505, 23211909921, 27181427073, 31763634737, 36344863281,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 41390995026, 43780629826, 0, 0, 0, 18630611475, 23211354531, 27181287843,
  31763634195, 36344965539, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 0, 39243511380, 43780629796, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41391589221, 45402392421, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 45501064278, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45501064551, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43780629801, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 0,
  0, 2557891617, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2451076692, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737137545
]⟩

private def group59_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902097941143, group59_pathWords63, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group59_pathWords63.checked 17902097941143 = true from checked_of_cells (cells := group59_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch11 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group59_seed0, group59_seed1, group59_seed2, group59_seed3, group59_seed4, group59_seed5, group59_seed6, group59_seed7, group59_seed8, group59_seed9, group59_seed10, group59_seed11, group59_seed12, group59_seed13, group59_seed14, group59_seed15, group59_seed16, group59_seed17, group59_seed18, group59_seed19, group59_seed20, group59_seed21, group59_seed22, group59_seed23, group59_seed24, group59_seed25, group59_seed26, group59_seed27, group59_seed28, group59_seed29, group59_seed30, group59_seed31, group59_seed32, group59_seed33, group59_seed34, group59_seed35, group59_seed36, group59_seed37, group59_seed38, group59_seed39, group59_seed40, group59_seed41, group59_seed42, group59_seed43, group59_seed44, group59_seed45, group59_seed46, group59_seed47, group59_seed48, group59_seed49, group59_seed50, group59_seed51, group59_seed52, group59_seed53, group59_seed54, group59_seed55, group59_seed56, group59_seed57, group59_seed58, group59_seed59, group59_seed60, group59_seed61, group59_seed62, group59_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end
