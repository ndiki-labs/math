module
import all RamseyC11.EightEdgeEars.Part01
import all RamseyC11.CliqueEarChecking

import all RamseyC11.EightEdgeEars.Part02Segment003


section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group7_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w2351, some w1, some w2086, some w19381, none, none, none, none, some w11, none, none,
  none, some w2085, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w2609, none,
  some w72, some w1510, none, none, none, none, none, none, none, some w2610, some w198, some w2773,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w3324, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w2566, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w4142, none, some w7897, some w1366,
  some w79, some w41, none, none, some w17, some w377, some w4141, none, none, none, none, none,
  none, none, none, none, some w26373, none, some w4156, some w362, some w16, some w381, none, none,
  none, none, some w553, some w4999, some w484, some w6475, none, none, none, none, none, none,
  none, some w638, some w21, some w649, none, none, none, none, none, none, none, none,
  some w693, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4964, none, some w515, some w2162, none, none,
  none, none, none, none, none, none, some w6058, some w631, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230
]
private def group7_pathWords0 : PathTable 10 := ⟨#[
  0, 156070550065, 251665994785, 298105545505, 361423673905, 0, 0, 0, 0,
  728121033265, 0, 0, 0, 298105545490, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371642216740, 0,
  517982987860, 582407497300, 0, 0, 0, 0, 0, 0, 0,
  448717328965, 509115306565, 577566347845, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386207895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23227638561, 0, 32621543985, 36899734065,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 23227638546, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 22588979619, 0,
  32621543955, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  28044833060, 31819706660, 36097896740, 0, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 0, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450812196, 0, 2023371044, 2275029284, 0, 0, 0, 0, 0,
  0, 0, 0, 2040730181, 2309165637, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671
]⟩

private def group7_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918805953047, group7_pathWords0, 3, [3, 4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group7_pathWords0.checked 17918805953047 = true from checked_of_cells (cells := group7_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w2351, some w1, some w2086, some w4187, some w182, some w5065, some w19624, none, some w11, none, none,
  none, some w2085, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w2609, none,
  some w3869, some w97, some w3568, some w19858, none, none, none, none, none, some w2610, some w198, some w2773,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w3324, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w2566, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w4142, some w4146, some w7897, some w1366,
  some w79, some w41, none, none, some w17, some w377, some w4141, none, none, none, none, none,
  none, none, none, some w18097, some w6446, some w277, some w4156, some w362, some w16, some w381, none, none,
  none, none, some w553, some w4999, some w484, some w6475, some w343, some w7416, none, none, none, none,
  none, some w638, some w21, some w649, some w7402, some w19068, none, none, none, none, none, none,
  some w693, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4964, none, none, some w2162, none, none,
  none, none, none, none, none, none, none, some w631
]
private def group7_pathWords1 : PathTable 10 := ⟨#[
  0, 156070550065, 251665994785, 298105545505, 361438419505, 434906896945, 490790754865, 576937499185, 0,
  728121033265, 0, 0, 0, 298105545490, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371642216740, 0,
  489956148820, 591146415700, 662249637460, 700389623380, 0, 0, 0, 0, 0,
  448717328965, 509115306565, 577566347845, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386207895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23227638561, 27181685297, 32621543985, 36899734065,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 23227638546, 0, 0,
  0, 0, 0, 0, 0, 0, 18631717395, 22589901219, 27181681059,
  32621543955, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  28044833060, 31819706660, 36097896740, 41390601812, 43774346836, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 41390602341, 43774351461, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450812196, 0, 0, 2275029284, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637
]⟩

private def group7_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918806016535, group7_pathWords1, 3, [3, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group7_pathWords1.checked 17918806016535 = true from checked_of_cells (cells := group7_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w2351, some w1, some w2086, none, none, some w4196, some w107, some w4037, some w32607, none, none,
  none, some w2085, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w2609, none,
  none, none, none, none, none, none, none, none, none, some w2610, some w198, some w2773,
  none, some w3739, none, none, none, none, none, none, some w5, some w173, none, some w91,
  none, none, none, none, none, none, none, some w6, some w247, some w3331, none, none,
  none, none, none, none, none, none, some w8, some w32875, none, none, none, none,
  none, none, none, none, none, some w2566, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w7897, some w1366,
  some w418, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w115,
  some w3675, some w5050, none, none, none, none, none, none, none, none, some w28421, some w29883,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w850, some w8410, some w193, some w6433, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w12562, some w8427, some w351, none, none, none, none, none, none,
  none, none, some w24622, some w2245, none, none, none, none, none, none, none, none,
  none, some w2382
]
private def group7_pathWords2 : PathTable 10 := ⟨#[
  0, 156070550065, 251665994785, 298105545505, 0, 0, 496765391905, 591152960545, 662356513825,
  702118515745, 0, 0, 0, 298105545490, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371642216740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  448717328965, 509115306565, 577566347845, 0, 728105161285, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728103133495, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727780050280, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 32621543985, 36899734065,
  41397146657, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40908366135, 45506445879, 0,
  0, 0, 0, 0, 0, 0, 0, 40585282920, 45486327144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1988731681,
  2256118561, 2557891617, 2844160801, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2253660471, 2556772919, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 2536654184,
  2735883624, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067641
]⟩

private def group7_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918806082071, group7_pathWords2, 2, [0, 6, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group7_pathWords2.checked 17918806082071 = true from checked_of_cells (cells := group7_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w2351, some w1, some w2086, none, none, none, none, none, some w11, none, none,
  none, some w2085, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w2609, some w155,
  some w2770, some w31290, none, none, none, none, none, none, none, some w2610, some w198, some w2773,
  none, none, none, none, none, none, none, none, some w5, some w173, some w3320, some w32423,
  none, none, none, none, none, none, none, some w6, some w247, some w3324, none, none,
  none, none, none, none, none, none, some w2616, some w269, none, none, none, none,
  none, none, none, none, none, some w2566, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w693, some w23, some w1250, some w9374, none, none, none, none, none, none, none, some w286,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w5577,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w11118, some w1140, some w612, some w3960, none, none, none, none,
  none, none, none, some w5216, some w3647, some w351, none, none, none, none, none, none,
  none, none, some w5222, some w2245, none, none, none, none, none, none, none, none,
  none, some w11175
]
private def group7_pathWords3 : PathTable 10 := ⟨#[
  0, 156070550065, 251665994785, 298105545505, 0, 0, 0, 0, 0,
  728121033265, 0, 0, 0, 298105545490, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371642216740, 435815067940,
  504266109220, 576995340580, 0, 0, 0, 0, 0, 0, 0,
  448717328965, 509115306565, 577566347845, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 662249428870, 700386212230, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386207895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428840, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 41390589302, 43774138246, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774138216,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2040734806, 2309170262, 2586911830, 2735883638, 0,
  0, 0, 0, 0, 0, 0, 2309170263, 2586911831, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 2586985832,
  2735883624, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883641
]⟩

private def group7_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918806475287, group7_pathWords3, 2, [5, 6, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group7_pathWords3.checked 17918806475287 = true from checked_of_cells (cells := group7_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w2351, some w1, some w2086, some w30344, some w4191, some w132, some w4408, none, some w11, none, none,
  none, some w2085, some w30343, some w4190, some w131, some w4407, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w2609, none,
  none, none, none, none, none, none, none, none, none, some w2610, some w198, some w2773,
  some w196, some w6221, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w3324, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w2566, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w21, some w649, some w1484, some w734, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6058, some w631, some w17707, some w6419, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w12560, some w1307, some w351, none, none, none, none, none, none,
  none, none, some w5222, some w2245, none, none, none, none, none, none, none, none,
  none, some w2382
]
private def group7_pathWords4 : PathTable 10 := ⟨#[
  0, 156070550065, 251665994785, 298105545505, 363033371425, 435007628065, 508224447265, 568386495265, 0,
  728121033265, 0, 0, 0, 298105545490, 363033371410, 435007628050, 508224447250, 568386495250,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371642216740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  448717328965, 509115306565, 577566347845, 662249441125, 700386416485, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386207895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373936709, 36400468549, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2040730181, 2309165637, 2586986597, 2737080165, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2216770199, 2586985831, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 2586985832,
  2735883624, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067641
]⟩

private def group7_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918822728215, group7_pathWords4, 2, [4, 6, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group7_pathWords4.checked 17918822728215 = true from checked_of_cells (cells := group7_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, none, some w1472, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1804, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w488, some w369, some w14, some w448, some w2672, some w914,
  some w80, some w982, none, none, some w17, some w377, some w15, none, none, some w988, some w85, some w1015,
  none, none, none, some w134, none, none, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, none, none, some w474, none, none, none, none,
  none, some w638, some w21, some w649, none, some w588, none, none, none, none, none, none,
  some w693, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w2549, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, some w23373, none, some w786,
  none, none, none, none, none, some w1181, none, none, none, some w6838, none, none,
  none, none, none, some w12717, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7818
]
private def group7_pathWords5 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 0, 581519517985, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726406551160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 15728006177, 18630681377, 23211909921, 27793175585, 31763704097, 36899734305,
  40926266145, 45489668897, 0, 0, 15729124674, 18630681362, 23211909906, 0, 0,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630611475, 0, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45400409447, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 695620657, 0, 1164413217, 0, 0, 0,
  0, 0, 2843104289, 0, 0, 0, 1164417586, 0, 0,
  0, 0, 0, 2843104306, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2737403476
]⟩

private def group7_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919275713079, group7_pathWords5, 3, [0, 1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group7_pathWords5.checked 17919275713079 = true from checked_of_cells (cells := group7_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, none, some w1558, some w148, none, some w11, none, none,
  none, some w2, none, none, some w1117, some w15638, none, none, none, none, none, none,
  some w1252, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w401, some w9456, none, some w135, none, none, none, none, none, some w4, none, some w4410,
  none, some w1177, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, some w4655, none, none,
  none, none, none, none, none, none, some w8, some w32495, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w369, none, none, some w820, some w1366,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w15138, some w8530, none, some w1506, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w115,
  none, some w29165, none, none, none, none, none, none, none, none, none, some w37,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, some w12549, some w1089, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, some w2162, none, some w3383,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2527, none, some w351, none, none, none, none, none, none,
  none, none, none, some w4555
]
private def group7_pathWords6 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 0, 517983061345, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 582407513410,
  0, 0, 0, 0, 0, 0, 361337686435, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 582407558740, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 581451813445, 0, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700454283655, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700454283640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630681377, 0, 0, 31763634737, 36899734065,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 32651744852, 36340738340, 0, 45507547940, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 0, 43778392727, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 2022851937,
  2306233377, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 2275029284, 0, 2844221732, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309169511, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837649016
]⟩

private def group7_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919275714071, group7_pathWords6, 2, [0, 3, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group7_pathWords6.checked 17919275714071 = true from checked_of_cells (cells := group7_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w4146, some w820, some w1366,
  some w79, some w41, none, none, some w17, some w377, some w15, none, none, none, none, none,
  none, none, none, some w134, none, some w277, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, some w407, some w343, some w474, none, none, none, none,
  none, some w638, some w21, some w649, none, some w588, none, none, none, none, none, none,
  some w693, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, none, some w1089, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2162, none, some w3813,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group7_pathWords7 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27181685297, 31763634737, 36899734065,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 0, 27181681059,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 36946736724, 41390601812, 43798525524, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 0,
  2306233377, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2275029284, 0, 2735896148, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group7_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919275778583, group7_pathWords7, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group7_pathWords7.checked 17919275778583 = true from checked_of_cells (cells := group7_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w148, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w1254,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w202, some w2442, some w820, some w1366,
  some w79, some w41, none, none, some w17, some w377, some w203, some w2494, none, none, none, none,
  none, none, none, some w134, none, some w1311, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, none, none, some w474, none, none, none, none,
  none, some w638, some w21, some w649, some w896, some w2217, none, none, none, none, none, none,
  some w693, some w23, none, some w2082, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w1089, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140, none, some w12664, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group7_pathWords8 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 22675039009, 27187061537, 31763634737, 36899734065,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 22675038994, 27187061522, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 0, 27186991635,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 41390589797, 43774478149, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 43798525014, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2306233377, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262, 0, 2737402966, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group7_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919275975191, group7_pathWords8, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group7_pathWords8.checked 17919275975191 = true from checked_of_cells (cells := group7_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w30553, some w2555, none, some w1561, some w11, none, none,
  none, some w2, none, none, none, some w31226, some w1396, some w32508, none, none, none, none,
  none, some w30550, some w1528, some w31223, none, some w0, none, none, none, none, some w7, none,
  none, some w19614, some w598, some w19869, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w32881,
  none, none, none, none, none, none, none, some w6, none, some w1610, none, none,
  none, none, none, none, none, none, some w8, some w32878, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w4570, none, some w1366,
  some w79, some w41, none, none, some w17, some w377, some w15, none, none, none, none, some w2026,
  none, none, none, some w18093, some w26369, some w2167, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, some w18543, some w2986, some w1009, none, none, none, none,
  none, some w638, some w21, some w649, some w1057, some w29899, none, none, none, none, none, none,
  some w693, some w23, some w28434, some w29898, none, none, none, none, none, none, none, some w115,
  some w35, some w2398, none, none, none, none, none, none, none, none, some w28431, some w29896,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2382
]
private def group7_pathWords9 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434902833025, 508217764225, 0, 662268372865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 555033781570,
  662255920450, 700492244290, 0, 0, 0, 0, 0, 434900597155, 508217624995,
  554660428195, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 554649089620, 662265427540, 700642326100, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 727863993430, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728017028455, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727834698520, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27181427073, 0, 36899734065,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 0,
  0, 0, 43780629826, 0, 0, 0, 18630672675, 22583736739, 27181287843,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 34689611348, 41390995028, 43790136916, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 41391589221, 45491499589, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 40669226070, 45491496022, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45501007207, 0,
  0, 0, 0, 0, 0, 0, 0, 40639931160, 45489668632,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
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
  0, 2737067641
]⟩

private def group7_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918740939287, group7_pathWords9, 3, [8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group7_pathWords9.checked 17918740939287 = true from checked_of_cells (cells := group7_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3180, some w4191, some w132, some w4408, none, some w11, none, none,
  none, some w2, none, some w4190, some w131, some w4407, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, none, some w5615,
  some w196, some w6221, none, none, none, none, none, none, some w5, some w173, none, some w32474,
  none, none, none, none, none, none, none, some w6, none, some w1679, none, none,
  none, none, none, none, none, none, some w8, some w32473, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w245, some w3660, some w1366,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w693, some w23, none, some w29274, none, none, none, none, none, none, none, some w115,
  none, some w4823, none, none, none, none, none, none, none, none, none, some w29273,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, some w6847, some w1089, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w11118, some w1140, none, some w17793, none, none, none, none,
  none, none, none, some w12560, none, some w351, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group7_pathWords10 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371384818225, 435007628065, 508224447265, 568386495265, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 435007628050, 508224447250, 568386495250,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 567493171045, 662249441125, 700386416485, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 700391588950, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700391638375, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700391581000, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 27188110113, 31764025905, 36899734065,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 43798463574, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 0, 43798512999, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43798455624,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 1985251617,
  2306233377, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2040734806, 2309170262, 0, 2737407062, 0,
  0, 0, 0, 0, 0, 0, 2216770199, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group7_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919292490263, group7_pathWords10, 2, [0, 5, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group7_pathWords10.checked 17919292490263 = true from checked_of_cells (cells := group7_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w1328, none, some w11, none, none,
  none, some w2, none, none, none, none, none, some w1103, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w461, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, none, some w2539, some w1366,
  some w79, some w41, none, none, some w1268, some w377, some w15, none, none, none, none, some w10321,
  none, none, none, some w678, none, none, some w2333, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, none, none, some w1746, none, none, none, none,
  none, some w638, some w21, some w649, none, some w1203, none, none, none, none, none, none,
  some w693, some w23, none, none, none, none, none, none, none, none, none, some w1467,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w1505, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, some w12451, none,
  none, none, none, some w1089, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1223,
  none, some w7830, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group7_pathWords11 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 581519424145, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 700507972930, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 0, 31763610257, 36899734065,
  40926265905, 45507564577, 0, 0, 13313205570, 18630681362, 23211909906, 0, 0,
  0, 0, 43781678402, 0, 0, 0, 18630611235, 0, 0,
  31763601827, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 0, 0, 43781748308, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 843409297, 0, 0, 0, 0,
  2306233377, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271560211, 0, 2843104291, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group7_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919007277591, group7_pathWords11, 3, [0, 2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group7_pathWords11.checked 17919007277591 = true from checked_of_cells (cells := group7_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, some w8049, none, none, none, none,
  some w26, some w2, some w698, none, some w793, some w9454, none, some w579, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w72, some w1510, none, none, none, none, none, none, none, some w31, none, none,
  none, some w4210, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, none, some w116, none, none, some w5546, some w27821,
  none, none, none, none, none, some w121, none, none, some w7889, some w2501, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1481, some w15191, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w870,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3051, none, some w4747,
  none, none, some w24173, some w24368, none, none, none, none, none, some w11055, none, none,
  some w24171, some w2587, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w1685, some w6060, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230
]
private def group7_pathWords12 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 582407578945, 0,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 582407505250,
  0, 702637560850, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 582407497300, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 702637547845, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 0, 18630611745, 0, 0, 32366552385, 36393084225,
  0, 0, 0, 0, 0, 18630611730, 0, 0, 32366478690,
  36899733810, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 32366470740, 36393002580, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 645438001, 0, 1164415777, 0, 0, 2033345857,
  2301781313, 0, 0, 0, 0, 0, 1164415762, 0, 0,
  2033272162, 2306233362, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371284, 2275029524, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671
]⟩

private def group7_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919812585999, group7_pathWords12, 2, [0, 1, 3, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group7_pathWords12.checked 17919812585999 = true from checked_of_cells (cells := group7_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w4191, some w132, some w4408, none, some w117, none, none,
  none, some w2, none, some w4190, some w131, some w4407, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w5615,
  some w196, some w1425, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, none, none, none, some w18278, some w1108, some w18552,
  none, none, none, none, none, none, none, some w18277, some w1157, some w18551, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w222, some w3537, none, none, none, none, none, none, none, none, none, some w272,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7757, none, none,
  none, some w9985, some w14582, some w1089, none, none, none, none, none, none, none, some w11082,
  some w17421, some w24216, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w12558, some w1942, none, none, none, none, none, none,
  none, none, none, some w2244
]
private def group7_pathWords13 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 435007628065, 508224447265, 568386495265, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 435007628050, 508224447250, 568386495250,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 567493171045, 662249441125, 726673950565, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 0, 0, 0, 27187974945, 31764026145, 35524154145,
  0, 0, 0, 0, 0, 0, 0, 27187974930, 31764026130,
  35524154130, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32366470230, 36393002070, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609646897, 0, 0, 0, 1699255073, 1985251633,
  2306233377, 0, 0, 0, 0, 0, 0, 0, 1699255058,
  1985251634, 2220259634, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2033263702, 2301699158, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2301773159
]⟩

private def group7_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919829361175, group7_pathWords13, 2, [0, 1, 5, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group7_pathWords13.checked 17919829361175 = true from checked_of_cells (cells := group7_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w70, none, some w11, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w2558, none, some w4432, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, some w173, none, some w2848,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w5536, some w320, some w1366,
  some w79, some w41, none, none, some w17, some w377, some w15, none, some w328, some w903, none, none,
  none, none, none, some w3651, some w280, some w4778, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w352, some w10223, none, some w29114, none, none, none, none,
  none, some w146, some w21, some w649, none, some w1168, none, none, none, none, none, none,
  some w159, some w3666, none, some w918, none, none, none, none, none, none, none, some w200,
  some w35, some w7969, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6050, none, some w2162, none, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2143, none, some w14763, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1581
]
private def group7_pathWords14 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 581517261460, 0, 700387326100, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 700387203190, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27792790065, 31764095777, 36899734065,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 31764095762,
  36344994354, 0, 0, 0, 0, 0, 19737760275, 23211885075, 27792790035,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32373936724, 36400468564, 0, 43774207892, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36400468549, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32373936726, 36400468566, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774200199, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1738158372, 0, 2275029284, 0, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309165654, 0, 2737084534, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735887992
]⟩

private def group7_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17920886325911, group7_pathWords14, 3, [3, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group7_pathWords14.checked 17920886325911 = true from checked_of_cells (cells := group7_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w70, none, some w2776, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1665, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w2877, some w488, some w2804, some w14, some w3154, some w320, some w5269,
  some w79, some w141, none, none, some w17, some w2879, some w15, some w3271, some w328, some w903, none, some w142,
  none, none, none, none, some w280, none, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, some w2500, some w162, some w2507, none, none, none, none,
  none, some w3394, some w21, some w649, none, some w1168, none, none, none, none, none, none,
  some w3835, some w18641, none, some w918, none, none, none, none, none, none, none, some w3667,
  some w35, some w3415, none, none, none, none, none, none, none, none, some w4169, some w6528,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17528, none, some w3134, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group7_pathWords15 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 581519909665, 0,
  701530412065, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726958036600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9823544625, 15728006177, 19737760545, 23211909921, 27792790305, 31764095777, 36400485409,
  40926265905, 45507564321, 0, 0, 15729124674, 19737760530, 23211909906, 27792790290, 31764095762,
  36344994354, 0, 45507564306, 0, 0, 0, 0, 23211885075, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 36899729700, 40926261540, 45489664292, 0, 0, 0, 0,
  0, 27792777525, 32373936709, 36400468549, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32367579990, 36394111830, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36844942695, 41390589287, 45434877287, 0,
  0, 0, 0, 0, 0, 0, 0, 39763269240, 45435016824,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2274644769, 0, 2843104033, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group7_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17920886326039, group7_pathWords15, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group7_pathWords15.checked 17920886326039 = true from checked_of_cells (cells := group7_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, some w70, none, none, none, none,
  some w26, some w2, some w698, none, some w793, some w69, none, some w50, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w72, some w1510, none, none, none, none, none, none, none, some w31, none, some w931,
  none, some w800, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1278, none, none,
  none, none, none, none, none, none, some w47, some w19853, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3384, none, some w369, none, none, some w320, some w27823,
  none, none, none, none, none, some w377, none, none, some w328, some w2501, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2675, some w266, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w268,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w9957, none, some w17279,
  none, none, some w11110, some w24321, none, none, none, none, none, some w6838, none, none,
  some w9118, some w2587, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w1685, some w6060, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230
]
private def group7_pathWords16 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 581519909665, 0,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 581519909650,
  0, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 582407497300, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 581466040645, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700388297095, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700388297080, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9572934977, 0, 18630681377, 0, 0, 31764095777, 36394328625,
  0, 0, 0, 0, 0, 18630681362, 0, 0, 31764095762,
  36899733810, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 32651683412, 36946650708, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 643078705, 0, 1233609265, 0, 0, 2022987297,
  2274645537, 0, 0, 0, 0, 0, 1164417586, 0, 0,
  1985255986, 2306233362, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371284, 2275029524, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671
]⟩

private def group7_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17920886327823, group7_pathWords16, 2, [0, 1, 3, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group7_pathWords16.checked 17920886327823 = true from checked_of_cells (cells := group7_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, none, some w70, none, some w11, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w1510, none, none, none, none, none, none, none, some w4, none, some w931,
  none, some w1458, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, some w1278, none, none,
  none, none, none, none, none, none, some w8, some w19853, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, none, some w320, some w1366,
  some w79, some w41, none, none, some w17, some w377, some w15, none, some w328, some w903, none, none,
  none, none, none, none, some w280, none, some w3279, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w2675, some w266, none, some w10315, none, none, none, none,
  none, some w638, some w21, some w649, none, some w29124, none, none, none, none, none, none,
  some w693, some w23, none, some w918, none, none, none, none, none, none, none, some w115,
  some w35, some w10328, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2280, none, none, some w1089, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, none, some w1896, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group7_pathWords17 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 582407497300, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581466040645, 0, 700388444485, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700388297095, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700388297080, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 0, 31764095777, 36899734065,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 31764095762,
  36344994354, 0, 0, 0, 0, 0, 0, 23211885075, 0,
  32367796755, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32651683412, 36946650708, 0, 43774277780, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 43774277957, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43795171719, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450812193, 0, 0,
  2306233377, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 0, 2844222021, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group7_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17920886327831, group7_pathWords17, 3, [0, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group7_pathWords17.checked 17920886327831 = true from checked_of_cells (cells := group7_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w70, none, some w11, none, none,
  none, some w2, none, some w83, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  none, some w178, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w2745, some w2442, some w320, some w1366,
  some w79, some w41, none, none, some w17, some w377, some w2744, some w2494, some w328, some w903, none, none,
  none, none, none, none, some w280, none, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, none, none, none, none, none, none, none,
  none, some w638, some w21, some w649, some w896, some w1168, none, none, none, none, none, none,
  some w693, some w23, none, some w918, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, some w1813, none, none,
  none, some w1917, none, some w4969, none, none, none, none, none, none, none, some w3376,
  none, some w8411, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140
]
private def group7_pathWords18 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23207715617, 27187061537, 31764095777, 36899734065,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 23207715602, 27187061522, 31764095762,
  36344994354, 0, 0, 0, 0, 0, 0, 23211885075, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 41390589797, 43793352549, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 611883569, 0, 0, 0, 1699324705, 0,
  2269750049, 0, 0, 0, 0, 0, 0, 0, 1699324690,
  0, 2269750034, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262
]⟩

private def group7_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17920886587927, group7_pathWords18, 3, [0, 1, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group7_pathWords18.checked 17920886587927 = true from checked_of_cells (cells := group7_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1228, some w4191, some w132, some w70, none, some w11, none, none,
  none, some w2, some w1227, some w4190, some w131, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w5615,
  some w196, some w178, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w8477, some w2147, some w320, some w1366,
  some w79, some w41, none, none, some w17, some w377, some w12813, some w2146, some w328, some w903, none, none,
  none, none, none, none, some w12830, none, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, none, none, none, none, none, none, none,
  none, some w638, some w21, some w649, some w1484, some w734, none, none, none, none, none, none,
  some w693, some w23, some w882, some w918, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2280, none, none, some w1089, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631
]
private def group7_pathWords19 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371385279265, 435007628065, 508224447265, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 371385279250, 435007628050, 508224447250, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 567493171045, 662249441125, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 22690767649, 27787895585, 31764095777, 36899734065,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 22690767634, 27787895570, 31764095762,
  36344994354, 0, 0, 0, 0, 0, 0, 23212868115, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 41390590070, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450812193, 0, 0,
  2306233377, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637
]⟩

private def group7_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17920903102999, group7_pathWords19, 3, [0, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group7_pathWords19.checked 17920903102999 = true from checked_of_cells (cells := group7_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w2351, some w1, some w2086, none, none, some w2038, some w70, none, some w11, none, none,
  none, some w2085, none, none, some w2037, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w2609, none,
  none, none, none, none, none, none, none, none, none, some w2610, some w198, some w2773,
  none, some w178, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w3324, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w2566, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w4142, none, some w320, some w2892,
  some w79, some w41, none, none, some w17, some w377, some w4141, none, some w328, some w2975, none, none,
  none, none, none, none, some w12834, none, some w4156, some w362, some w16, some w381, none, none,
  none, none, some w553, some w4999, some w484, some w6475, none, none, none, none, none, none,
  none, some w638, some w21, some w649, none, some w1168, none, none, none, none, none, none,
  some w693, some w23, none, some w918, none, none, none, none, none, none, none, some w115,
  some w35, some w5286, none, none, none, none, none, none, none, none, some w348, some w15377,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, none, some w12661, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2245
]
private def group7_pathWords20 : PathTable 10 := ⟨#[
  0, 156070550065, 251665994785, 298105545505, 0, 0, 517095400225, 581519909665, 0,
  728121033265, 0, 0, 0, 298105545490, 0, 0, 517095400210, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371642216740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  448717328965, 509115306565, 577566347845, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386207895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23227638561, 0, 31764095777, 36059063073,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 23227638546, 0, 31764095762,
  36059063058, 0, 0, 0, 0, 0, 0, 23227613715, 0,
  32621543955, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  28044833060, 31819706660, 36097896740, 0, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774154855, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774154600,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 0, 2737084261, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883624
]⟩

private def group7_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17920953434647, group7_pathWords20, 3, [4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group7_pathWords20.checked 17920953434647 = true from checked_of_cells (cells := group7_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, none, some w4855, none, some w11, none, none,
  some w26, some w2, some w285, none, none, some w4854, none, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, some w689, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w1058, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w1233, some w11362, some w350,
  some w79, some w41, none, none, some w1740, some w377, some w15, some w1689, some w11361, some w360, some w124, some w88,
  none, none, none, none, none, some w368, none, some w362, some w16, some w381, none, none,
  none, none, some w1900, some w82, some w1332, some w3988, none, none, none, none, none, none,
  none, some w2019, some w86, some w1978, none, none, none, none, none, none, none, none,
  some w2121, some w90, none, some w4380, none, none, none, none, none, none, none, some w268,
  some w113, some w2172, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2587, none, some w2436, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group7_pathWords21 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 0, 581525189185, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 0, 581525188930,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 581525189140, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27792851505, 31769375297, 36345324321,
  40926265905, 45507564577, 0, 0, 15728006162, 18630681362, 23211909906, 27792851250, 31769375042,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 0, 0, 27792851475,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212995092,
  27793175060, 31769375252, 36345324308, 0, 0, 0, 0, 0, 0,
  0, 27810537797, 32373940549, 36400472389, 0, 0, 0, 0, 0,
  0, 0, 0, 32651744342, 36946711638, 0, 43776317558, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43789867399, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2306233362, 0, 2843104274, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group7_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17923033809439, group7_pathWords21, 3, [1, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group7_pathWords21.checked 17923033809439 = true from checked_of_cells (cells := group7_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, none, some w3565, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w172, none, some w3730, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w1233, some w6463, some w350,
  some w79, some w41, none, none, some w17, some w377, some w15, none, none, some w360, none, none,
  none, none, none, some w3387, some w319, some w368, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w622, some w1284, none, some w29125, none, none, none, none,
  none, some w638, some w21, some w649, none, some w6512, none, none, none, none, none, none,
  some w693, some w23, none, some w1377, none, none, none, none, none, none, none, some w115,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6385,
  none, none, none, some w1089, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2162, none, some w25119,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w10086
]
private def group7_pathWords22 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 0, 581469313585, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 581525188900, 0, 700388444500, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27792851505, 31713499697, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 0,
  36345324306, 0, 0, 0, 0, 0, 18681913875, 22588918179, 27792851475,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 31769375012, 36345324324, 0, 43774277972, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 43774277781, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1167619617, 0, 0, 0,
  2306233377, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2275029284, 0, 2737207636, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2840864376
]⟩

private def group7_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17923033811479, group7_pathWords22, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group7_pathWords22.checked 17923033811479 = true from checked_of_cells (cells := group7_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, some w1424, none, some w4435, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, none, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, some w173, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w2928, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4559, some w488, some w2665, some w14, some w1233, some w2390, some w350,
  some w79, some w41, none, none, some w17, some w2878, some w15, none, some w254, some w360, none, some w6521,
  none, none, none, none, none, some w368, none, some w362, some w16, some w381, none, none,
  none, none, some w5527, some w22, some w5259, some w27826, none, some w165, none, none, none, none,
  none, some w638, some w21, some w1691, some w160, some w1950, none, none, none, none, none, none,
  some w4584, some w27825, none, some w1377, none, none, none, none, none, none, none, some w5019,
  some w35, some w4386, none, none, none, none, none, none, none, none, some w5279, some w6182,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24325, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group7_pathWords23 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 582407836705, 0,
  701816722465, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727260935800, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9757554225, 15728006177, 18681914145, 23211909921, 27792851505, 32652022817, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18681914130, 23211909906, 0, 32373957954,
  36345324306, 0, 43863545154, 0, 0, 0, 0, 0, 27792851475,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 24032719140,
  27793174820, 32368898340, 36395430180, 0, 45507555620, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36899590725, 40926122565, 45489525317, 0, 0, 0,
  0, 0, 0, 32368763190, 36395295030, 0, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36863873895, 41390589287, 45453808487, 0,
  0, 0, 0, 0, 0, 0, 0, 40066168440, 45453817464,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2274714401, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group7_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17923033813527, group7_pathWords23, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group7_pathWords23.checked 17923033813527 = true from checked_of_cells (cells := group7_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w3696, some w1, some w2356, none, some w2554, some w132, some w4408, none, some w11, none, none,
  none, some w2355, none, some w2553, some w131, some w4407, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, none, none, none, none, none, none, some w4, none, some w5615,
  some w196, some w6221, none, none, none, none, none, none, some w5, some w173, none, some w32427,
  none, none, none, none, none, none, none, some w6, none, some w4207, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w3325, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w245, some w3834, some w350,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w693, some w23, none, some w29232, none, none, none, none, none, none, none, some w115,
  none, some w6517, none, none, none, none, none, none, none, none, none, some w37,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, some w3954, some w17501, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w11118, some w1140, none, some w7285, none, none, none, none,
  none, none, none, some w12560, none, some w351, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group7_pathWords24 : PathTable 10 := ⟨#[
  0, 156890405425, 251665994785, 311223231265, 0, 444602098465, 508224447265, 568386495265, 0,
  728121033265, 0, 0, 0, 311223231250, 0, 444602098450, 508224447250, 568386495250,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 567493171045, 662249441125, 700386416485, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 700386408790, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386415975, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386408025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 27188110113, 32285238049, 36345324321,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 43793283414, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 0, 43793290599, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 1985585953,
  2220466977, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2040734806, 2309170262, 0, 2737080662, 0,
  0, 0, 0, 0, 0, 0, 2216770199, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group7_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17923050586647, group7_pathWords24, 2, [0, 5, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group7_pathWords24.checked 17923050586647 = true from checked_of_cells (cells := group7_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w1233, some w820, some w350,
  some w79, some w41, none, none, some w17, some w377, some w15, none, none, some w360, none, none,
  none, none, none, some w134, none, some w368, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w622, some w1284, none, some w474, none, none, none, none,
  none, some w638, some w21, some w649, none, some w588, none, none, none, none, none, none,
  some w693, some w23, none, some w1377, none, none, none, none, none, none, none, some w115,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, none, some w1089, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2162, none, some w7818,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group7_pathWords25 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27792851505, 31763634737, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 0,
  36345324306, 0, 0, 0, 0, 0, 18630611475, 0, 27792851475,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 31769375012, 36345324324, 0, 43798525524, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 0,
  2306233377, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2275029284, 0, 2737403476, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group7_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17923570680343, group7_pathWords25, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group7_pathWords25.checked 17923570680343 = true from checked_of_cells (cells := group7_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, none, none, none, some w11, none, none,
  some w26, some w2, some w285, none, none, none, none, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w846,
  none, none, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, some w8745, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w1249, some w1297, some w1366,
  some w79, some w41, none, none, some w1740, some w377, some w15, some w1035, some w1846, some w2501, some w124, some w88,
  none, none, none, none, none, none, some w297, some w362, some w16, some w381, none, none,
  none, none, some w1900, some w82, none, some w1272, none, none, none, none, none, none,
  none, some w2019, some w1402, some w1978, none, none, none, none, none, none, none, none,
  some w2121, some w90, none, none, none, none, none, none, none, none, none, some w268,
  some w113, some w3548, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, some w2798, none, none,
  none, none, none, none, none, some w1181, none, none, none, none, none, none,
  none, none, none, some w2436
]
private def group7_pathWords26 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 0, 0, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 0, 0,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637866360, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27793175105, 32369885745, 36899734065,
  40926265905, 45507564577, 0, 0, 15728006162, 18630681362, 23211909906, 27793174850, 32369885490,
  36899733810, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  32369885715, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212995092,
  27793175060, 0, 36349555220, 0, 0, 0, 0, 0, 0,
  0, 27810537797, 31837069637, 36400472389, 0, 0, 0, 0, 0,
  0, 0, 0, 32651744342, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43776305543, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609655345, 0, 0, 0, 0, 0,
  0, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2843104274
]⟩

private def group7_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17927328776735, group7_pathWords26, 3, [0, 1, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group7_pathWords26.checked 17927328776735 = true from checked_of_cells (cells := group7_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, some w8049, none, none, none, none,
  some w26, some w2, some w698, none, some w793, some w9454, none, some w50, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w72, some w1510, none, none, none, none, none, none, none, some w31, none, some w846,
  none, some w800, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, some w8745, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3384, some w130, some w369, some w14, none, some w15139, some w1067,
  none, none, none, none, some w1740, some w377, some w15, none, some w1846, some w2501, some w124, some w88,
  none, none, none, some w1173, some w12808, none, some w1817, some w2758, some w123, some w93, none, none,
  none, none, some w1900, some w82, some w2675, some w1272, none, some w1451, none, none, none, none,
  none, some w2019, some w1402, some w1978, some w1288, some w1359, none, none, none, none, none, none,
  some w2121, some w90, none, none, none, none, none, none, none, none, none, some w268,
  some w113, some w3548, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w5488, some w6060, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230
]
private def group7_pathWords27 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 582407578945, 0,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 582407505250,
  0, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 582407497300, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637866360, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9572934977, 15729124673, 18630681377, 23211909921, 0, 32651765057, 36946732353,
  0, 0, 0, 0, 15728006162, 18630681362, 23211909906, 0, 32369885490,
  36899733810, 40926265650, 45507564562, 0, 0, 0, 17488644515, 22567877027, 0,
  32369885475, 36899733795, 40926265635, 45507564563, 0, 0, 0, 0, 23212995092,
  27793175060, 32651683412, 36349555220, 0, 45507552020, 0, 0, 0, 0,
  0, 27810537797, 31837069637, 36400472389, 40926064965, 45507551557, 0, 0, 0,
  0, 0, 0, 32651744342, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43776305543, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1989816852, 2275029524, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671
]⟩

private def group7_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17927328778767, group7_pathWords27, 3, [3, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group7_pathWords27.checked 17927328778767 = true from checked_of_cells (cells := group7_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w2911, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w2007, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w2096, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w4146, some w1297, some w1366,
  some w79, some w41, none, none, some w17, some w377, some w15, none, none, none, none, none,
  none, none, none, some w2743, none, some w277, some w297, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w4580, some w503, some w343, some w19067, none, none, none, none,
  none, some w638, some w532, some w649, none, some w5858, none, none, none, none, none, none,
  some w693, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1747, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, none, some w1296, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2162, none, some w3813,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6430
]
private def group7_pathWords28 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 580430240305, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 700389561940, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386208120, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27181685297, 32369885745, 36899734065,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18632700435, 0, 27181681059,
  32369885715, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 30622258772, 36349554980, 41390601812, 43774350932, 0, 0, 0, 0,
  0, 27810533957, 31837065797, 36400468549, 0, 43774347621, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793082759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 0,
  2271847201, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2275029284, 0, 2735896148, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2841985656
]⟩

private def group7_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17927328842263, group7_pathWords28, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group7_pathWords28.checked 17927328842263 = true from checked_of_cells (cells := group7_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w107, none, some w1802, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w1533, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w3268, some w488, some w2208, some w14, none, some w5001, some w1366,
  some w418, some w41, none, none, some w17, some w2246, some w15, none, none, some w246, none, some w6176,
  none, none, none, none, none, none, some w297, some w362, some w16, some w381, none, none,
  none, none, some w3527, some w22, none, some w503, none, none, none, none, none, none,
  none, some w3832, some w532, some w3668, none, some w3174, none, none, none, none, none, none,
  some w693, some w2295, some w181, some w2350, none, none, none, none, none, none, none, some w2981,
  some w35, some w2992, none, none, none, none, none, none, none, none, some w3542, some w4829,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w11118, some w1372, none, some w6083, none, none, none, none,
  none, none, none, some w8420, none, some w8455, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group7_pathWords29 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 591152960545, 0,
  702102787105, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727548302200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754478385, 15728006177, 18632700705, 23211909921, 0, 31047701537, 36899734065,
  41397146657, 45507564577, 0, 0, 15729124674, 18632700690, 23211909906, 0, 0,
  36947060034, 0, 43881424194, 0, 0, 0, 0, 0, 0,
  32369885715, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23245304100,
  27793174820, 0, 36349554980, 0, 0, 0, 0, 0, 0,
  0, 28327481925, 31837065797, 36883862085, 0, 45473796677, 0, 0, 0,
  0, 0, 0, 32651682902, 36896318550, 40922850390, 45486253142, 0, 0,
  0, 0, 0, 0, 0, 36881834295, 41390589287, 45471768887, 0,
  0, 0, 0, 0, 0, 0, 0, 40353534840, 45471769464,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2040734806, 2268144726, 0, 2842895446, 0,
  0, 0, 0, 0, 0, 0, 2305114679, 0, 2841985591,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group7_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17927328907799, group7_pathWords29, 3, [5, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group7_pathWords29.checked 17927328907799 = true from checked_of_cells (cells := group7_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w666, none, some w11, none, none,
  none, some w2, none, some w83, none, some w665, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w68,
  none, some w1544, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w2096, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w3526, some w2442, some w3157, some w1366,
  some w79, some w41, none, none, some w17, some w377, some w3525, some w2494, some w3156, some w6927, none, none,
  none, none, none, none, some w2970, none, some w297, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, some w503, none, none, none, none, none, none,
  none, some w638, some w532, some w649, some w896, some w29108, none, none, none, none, none, none,
  some w693, some w23, none, some w7968, none, none, none, none, none, none, none, some w115,
  some w35, some w1747, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, some w2798, none, none,
  none, some w149, none, some w1296, none, none, none, none, none, none, none, some w312,
  none, some w2243, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140
]
private def group7_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 580985135905, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 580985135890,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 700386347365, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386208120, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 22672941857, 27187061537, 31229322017, 36899734065,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 22672941842, 27187061522, 31229322002,
  36311570994, 0, 0, 0, 0, 0, 0, 23245308435, 0,
  32369885715, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 36349554980, 0, 0, 0, 0, 0, 0,
  0, 27810533957, 31837065797, 36400468549, 41390589797, 43774146917, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 43774146710, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793082759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609655345, 0, 0, 0, 1737073441, 0,
  2271847201, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 2271847186, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262
]⟩

private def group7_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17927329038871, group7_pathWords30, 3, [0, 1, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group7_pathWords30.checked 17927329038871 = true from checked_of_cells (cells := group7_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3422, some w4191, some w3306, some w4408, none, some w11, none, none,
  none, some w2, some w3421, some w4190, some w3305, some w4407, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w4850, some w68,
  some w196, some w6221, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w2096, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w8477, none, some w1297, some w4157,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w532, some w649, none, some w734, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w115,
  none, some w7414, none, none, none, none, none, none, none, none, none, some w37,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2280, none, some w2142, some w1296, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6058, some w631, none, some w6419, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17500, none, some w351, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group7_pathWords31 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 363049100065, 435007628065, 516560626465, 568386495265, 0,
  728121033265, 0, 0, 0, 298089816850, 363049100050, 435007628050, 516560626450, 568386495250,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 516504660325, 581592879685, 662249441125, 700386416485, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386208120, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 22690767649, 0, 32369885745, 35524289313,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 31837065797, 36400468549, 0, 43774150501, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 0, 43774151015, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450812193, 0, 2023117857,
  2271847201, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2040730181, 2309165637, 0, 2737080165, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2216929639, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group7_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17927345553943, group7_pathWords31, 2, [0, 4, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group7_pathWords31.checked 17927345553943 = true from checked_of_cells (cells := group7_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w884, none, none, some w614, some w11, none, none,
  some w26, some w2, some w285, some w661, none, none, some w228, some w50, none, none, none, some w25,
  some w8010, some w3078, none, none, some w227, some w0, none, none, none, none, some w27, some w344,
  none, none, some w3197, some w667, none, none, none, none, none, some w10402, none, none,
  none, none, none, none, none, none, none, none, some w11699, none, none, none,
  none, none, none, none, none, none, none, some w11720, none, none, none, none,
  none, none, none, none, none, none, some w11748, none, none, none, none, none,
  none, none, none, none, none, some w11762, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, some w1249, some w1690, some w1375,
  some w79, some w41, none, none, some w436, some w51, some w15, some w1035, some w1413, some w913, some w124, some w88,
  none, none, none, some w158, some w111, some w10158, some w11380, some w881, some w16, some w93, none, none,
  none, none, some w563, some w82, some w895, some w11410, some w1225, some w1131, none, none, none, none,
  none, some w400, some w11382, none, none, none, none, none, none, none, none, none,
  some w479, some w13034, none, none, none, none, none, none, none, none, none, some w662,
  some w13129, none, none, none, none, none, none, none, none, none, some w711, some w13179,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, some w5480, none,
  none, none, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w611
]
private def group7_pathWords32 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690801745, 0, 0, 654820256305,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 444690797890, 0, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 371390555155, 444690744595, 0,
  0, 654820250275, 728121033235, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 0, 654820063780, 728121021220, 0, 0, 0, 0, 0,
  444690801685, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983060310, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147570535, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662268106360, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700685051785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 27793175105, 32373941329, 36344965681,
  40926265905, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 27793174850, 32373937474,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27793171475,
  32373884179, 36344959651, 40926265875, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373940564, 36344773156, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373941269, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946723158, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391756647, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43792815736,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983070289, 0, 0, 0, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2557891603
]⟩

private def group7_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997926495, group7_pathWords32, 3, [0, 2, 8]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group7_pathWords32.checked 18038997926495 = true from checked_of_cells (cells := group7_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w3865, some w2906, none, none, some w110, some w13, none, none,
  some w26, some w2, some w824, some w1491, none, none, some w228, some w12, none, none, none, some w25,
  some w3557, some w2005, none, none, some w227, some w56, none, none, none, none, some w27, some w344,
  none, none, some w2917, some w1781, none, none, none, none, none, some w30736, none, none,
  none, none, none, none, none, none, none, none, some w31127, none, none, none,
  none, none, none, none, none, none, none, some w31603, none, none, none, none,
  none, none, none, none, none, none, some w32022, none, none, none, none, none,
  none, none, none, none, none, some w32395, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, some w15043, some w6126, some w526,
  some w80, some w449, none, none, some w436, some w51, some w15, some w1845, some w4351, some w913, some w85, some w88,
  none, none, none, some w158, some w111, some w15041, some w5820, some w881, some w123, some w93, none, none,
  none, none, some w563, some w82, some w895, some w9288, some w3545, some w3550, none, none, none, none,
  none, some w400, some w27379, none, none, none, none, none, none, none, none, none,
  some w479, some w28034, none, none, none, none, none, none, none, none, none, some w662,
  some w28673, none, none, none, none, none, none, none, none, none, some w711, some w29053,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2063, none, none, none, none,
  some w611, none, none, none, none, none, none, none, none, none, some w5220
]
private def group7_pathWords33 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390554945, 444690740305, 0, 0, 654820260385,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 444690810130, 0, 0,
  654820250530, 728121033490, 0, 0, 0, 298089816595, 371390554435, 444690732355, 0,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 0, 654820059700, 728121020980, 0, 0, 0, 0, 0,
  444690740245, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982077270, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591131841895, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662016448120, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696658519945,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 27793171265, 32373879889, 36344969761,
  40926266145, 45507564593, 0, 0, 15729124626, 18630613554, 23211909906, 27793175570, 32373949714,
  36344959906, 40926266130, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27793170755,
  32373871939, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373940564, 36344769076, 40926253620, 45507563828, 0, 0, 0, 0,
  0, 27793175061, 32373879829, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36945740118, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41376028007, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43541157496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413347, 0,
  0, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557890868
]⟩

private def group7_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997926511, group7_pathWords33, 3, [2, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group7_pathWords33.checked 18038997926511 = true from checked_of_cells (cells := group7_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w100, none, none, some w614, some w11, none, none,
  some w26, some w2, some w285, some w477, none, none, some w228, some w50, none, none, none, some w25,
  some w8010, some w4635, none, none, some w227, some w0, none, none, none, none, some w27, some w490,
  none, none, some w4424, some w397, none, none, none, none, none, some w30738, none, none,
  none, none, none, none, none, none, none, none, some w31132, none, none, none,
  none, none, none, none, none, none, none, some w31616, none, none, none, none,
  none, none, none, none, none, none, some w32032, none, none, none, none, none,
  none, none, none, none, none, some w32407, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w209, some w14, some w1249, some w281, some w1375,
  some w2504, some w141, none, none, some w17, some w51, some w15, some w1035, some w851, some w913, some w124, some w142,
  none, none, none, some w158, some w111, some w10158, some w5260, some w881, some w16, some w93, none, none,
  none, none, some w563, some w82, some w1322, some w5265, some w684, some w1276, none, none, none, none,
  none, some w752, some w27383, none, none, none, none, none, none, none, none, none,
  some w862, some w28040, none, none, none, none, none, none, none, none, none, some w1053,
  some w28683, none, none, none, none, none, none, none, none, none, some w1129, some w29087,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w11043, none, none, none,
  none, none, some w1615, none, none, none, none, none, none, none, none, none,
  some w611
]
private def group7_pathWords34 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690813985, 0, 0, 654820256305,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 444690813970, 0, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 371390555155, 444690732115, 0,
  0, 654820250275, 728121033235, 0, 0, 0, 0, 371390558740, 444690731860,
  0, 0, 654820221460, 728121029140, 0, 0, 0, 0, 0,
  444690743605, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982131030, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591132702055, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662030210680, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696878720905,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630613537, 23211909921, 27793175105, 32373953569, 36344965681,
  40926263841, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793174850, 32373953554,
  36344959906, 40926265650, 45507564306, 0, 0, 0, 18630613539, 23211909651, 27793171475,
  32373871699, 36344959651, 40926265875, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373871444, 36344930836, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27793170741, 32373883189, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36945793878, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41376888167, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43554920056,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 895977890, 0, 0, 0,
  0, 0, 2557891346, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2557891603
]⟩

private def group7_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997926687, group7_pathWords34, 3, [1, 2, 8]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group7_pathWords34.checked 18038997926687 = true from checked_of_cells (cells := group7_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w3865, some w4636, none, none, some w110, some w13, none, none,
  some w26, some w2, some w824, some w477, none, none, some w228, some w12, none, none, none, some w25,
  some w3557, some w4635, none, none, some w227, some w56, none, none, none, none, some w27, some w490,
  none, none, some w4424, some w397, none, none, none, none, none, some w30735, none, none,
  none, none, none, none, none, none, none, none, some w31119, none, none, none,
  none, none, none, none, none, none, none, some w31585, none, none, none, none,
  none, none, none, none, none, none, some w32004, none, none, none, none, none,
  none, none, none, none, none, some w32368, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w183, some w51, none, none, none, none, some w85, some w142,
  none, none, none, some w158, none, none, none, none, some w123, some w93, none, none,
  none, none, none, none, none, none, some w684, some w1276, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w11043, some w5205, none, none,
  none, none, some w1615, some w2207, none, none, none, some w2063, none, none, none, none,
  some w611, some w5795, none, none, none, none, none, none, none, none, some w6068, some w3139,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w7283
]
private def group7_pathWords35 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390554945, 444690740545, 0, 0, 654820260385,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 444690813970, 0, 0,
  654820250530, 728121033490, 0, 0, 0, 298089816595, 371390554435, 444690732115, 0,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444690731860,
  0, 0, 654820221460, 728121029140, 0, 0, 0, 0, 0,
  444690732085, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981946710, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129752935, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661983024760, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696123746185,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 14049315234, 18630613554, 0, 0, 0,
  0, 40926266130, 45507564306, 0, 0, 0, 18630613539, 0, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 895977890, 1164413346, 0, 0,
  0, 0, 2557891346, 2844222770, 0, 0, 0, 1164413347, 0,
  0, 0, 0, 2557891603, 2844222787, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891348, 2844222772, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2721408905
]⟩

private def group7_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997926703, group7_pathWords35, 2, [1, 2, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group7_pathWords35.checked 18038997926703 = true from checked_of_cells (cells := group7_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, some w4636, none, none, none, none, none, none,
  some w26, some w2, none, some w477, none, none, some w228, some w50, none, none, none, some w25,
  none, some w4635, none, none, some w227, some w56, none, none, none, none, some w27, some w30737,
  none, none, some w4424, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w209, some w14, some w2252, some w5549, none,
  some w2504, some w141, none, none, some w436, some w51, some w15, some w3658, some w851, some w913, some w124, some w142,
  none, none, none, some w158, some w111, some w15042, some w5260, some w881, some w123, some w93, none, none,
  none, none, some w563, some w82, some w27381, some w5265, some w684, some w1276, none, none, none, none,
  none, some w400, some w86, none, none, none, none, none, none, none, none, none,
  some w479, some w90, none, none, none, none, none, none, none, none, none, some w662,
  some w113, none, none, none, none, none, none, none, none, none, some w711, some w114,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w11043, none, none, none,
  none, none, some w1615, some w1641, none, none, none, none, none, none, none, none,
  some w611, some w2166, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w7812
]
private def group7_pathWords36 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 444690740545, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690813970, 0, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 444690732115, 0,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444690740500,
  0, 0, 654820221460, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630613537, 23211909921, 27793175873, 32373880129, 0,
  40926263841, 45507564321, 0, 0, 15729124626, 18630613554, 23211909906, 27793175826, 32373953554,
  36344959906, 40926265650, 45507564306, 0, 0, 0, 18630613539, 23211909651, 27793170771,
  32373871699, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373880084, 36344930836, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 895977890, 0, 0, 0,
  0, 0, 2557891346, 2844222738, 0, 0, 0, 0, 0,
  0, 0, 0, 2557891603, 2844222739, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719311753
]⟩

private def group7_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997926735, group7_pathWords36, 3, [1, 2, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group7_pathWords36.checked 18038997926735 = true from checked_of_cells (cells := group7_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w1558, none, some w614, some w11, none, none,
  some w26, some w2, some w730, none, some w1117, none, some w228, some w50, none, none, none, some w25,
  some w8010, none, some w8038, none, some w227, some w0, none, none, none, none, some w27, none,
  some w401, none, none, none, none, none, none, none, none, some w31, some w15605, none,
  some w8720, some w1177, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w14894, none, some w15, none, none, none, some w124, some w88,
  none, none, none, none, some w111, none, none, none, some w16, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1709, some w1676, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w19092, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2202, none, some w829, none,
  none, none, some w398, some w2963, none, none, none, none, some w2736, none, none, none,
  some w611, some w5513, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4317, some w6434, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2486
]
private def group7_pathWords37 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 517983061345, 0, 654820256305,
  728121033265, 0, 0, 251665994770, 298089816850, 361154255410, 0, 517983003970, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 371390555155, 0, 517982148115,
  0, 654820250275, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983060325, 0, 654816027205, 728120767045, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15729123650, 0, 23211909906, 0, 0,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 23211909651, 0,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 40925999685, 45507547717, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43792820105, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070226, 0, 1450744370, 0,
  0, 0, 2557891602, 2844221746, 0, 0, 0, 0, 1450744355,
  0, 0, 0, 2557891603, 2844221731, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557874757, 2844221765, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736875401
]⟩

private def group7_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997927455, group7_pathWords37, 2, [1, 2, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group7_pathWords37.checked 18038997927455 = true from checked_of_cells (cells := group7_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w3865, none, some w4199, none, some w110, some w13, none, none,
  some w26, some w2, some w824, none, some w3562, none, some w228, some w12, none, none, none, some w25,
  some w1589, none, some w3872, none, some w227, some w56, none, none, none, none, some w27, none,
  some w401, none, none, none, none, none, none, none, none, some w31, some w31128, none,
  some w4652, some w3332, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w25935, none, some w15, none, none, none, some w85, some w88,
  none, none, none, none, some w111, none, none, none, some w123, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4806, some w5052, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w29054, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2202, none, some w829, none,
  none, none, some w398, some w2963, none, none, none, none, some w2736, none, none, none,
  some w611, some w5513, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w8429, some w6434, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2486
]
private def group7_pathWords38 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390554945, 0, 517982078305, 0, 654820260385,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 0, 517983196690, 0,
  654820250530, 728121033490, 0, 0, 0, 298089816595, 361154255395, 0, 517981955395,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517982077285, 0, 654815961925, 728120763205, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 13982206370, 0, 23211909906, 0, 0,
  0, 40926266130, 45507564562, 0, 0, 0, 0, 23211909651, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 40925995845, 45507547973, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541161865, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070226, 0, 1450744370, 0,
  0, 0, 2557891602, 2844221746, 0, 0, 0, 0, 1450744355,
  0, 0, 0, 2557891603, 2844221731, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557875013, 2844221765, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736875401
]⟩

private def group7_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997927471, group7_pathWords38, 2, [1, 2, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group7_pathWords38.checked 18038997927471 = true from checked_of_cells (cells := group7_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, some w884, some w1558, none, some w614, some w11, none, none,
  some w11632, some w2, none, some w661, some w1117, none, none, none, none, none, none, some w25,
  some w8664, some w3078, some w8038, none, some w31930, some w0, none, none, none, none, some w7, some w344,
  some w401, none, some w3197, some w667, none, none, none, none, none, some w4, none, none,
  some w8720, some w1177, none, none, none, none, none, none, some w11700, none, none, none,
  none, none, none, none, none, none, none, some w13386, none, none, none, none,
  none, none, none, none, none, none, some w13426, none, none, none, none, none,
  none, none, none, none, none, some w13454, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4764, some w209, none, none, none, none,
  some w79, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w14905, none, none, none, none, some w16, none, none, none,
  none, none, none, none, none, none, some w1225, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w5480, some w17239,
  none, none, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2063, none, none, none, none,
  some w17693, none, none, none, none, none, none, none, none, none, some w2431
]
private def group7_pathWords39 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 444690801745, 517983061345, 0, 654820256305,
  728121033265, 0, 0, 251665978690, 298089816850, 0, 444690797890, 517983003970, 0,
  0, 0, 0, 0, 0, 298089816595, 361491887635, 444690744595, 517982148115,
  0, 654816133795, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  517983049300, 0, 654820063780, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654816027205, 728120767045, 0, 0, 0, 0,
  0, 0, 517983061270, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147585895, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662268352120, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700688983945,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13599536721, 18630613537, 0, 0, 0, 0,
  40926265905, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 17894503955, 0, 0,
  0, 0, 40926265875, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 40926253860, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983070289, 1118406497, 0, 0, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413347, 0,
  0, 0, 0, 2586072595, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557890852
]⟩

private def group7_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997927511, group7_pathWords39, 2, [0, 2, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group7_pathWords39.checked 18038997927511 = true from checked_of_cells (cells := group7_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w4394, some w2906, some w4199, none, some w110, some w13, none, none,
  some w30132, some w2, some w4396, some w1491, some w3562, none, some w31931, some w12, none, none, none, some w25,
  none, some w2005, some w3872, none, none, none, none, none, none, none, some w77, some w344,
  some w401, none, some w2917, some w1781, none, none, none, none, none, some w66, none, none,
  some w4652, some w3332, none, none, none, none, none, none, some w31129, none, none, none,
  none, none, none, none, none, none, none, some w31605, none, none, none, none,
  none, none, none, none, none, none, some w32023, none, none, none, none, none,
  none, none, none, none, none, some w32397, none, none, none, none, none, none,
  none, none, none, none, none, some w971, none, some w209, none, none, none, none,
  some w80, none, none, none, none, some w6889, none, none, none, none, some w85, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3545, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14458, none, some w9966,
  none, none, none, none, some w2163, none, none, none, none, some w5205, none, none,
  none, none, some w14714, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w5220
]
private def group7_pathWords40 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361627223905, 444690740305, 517982078305, 0, 654820260385,
  728121033505, 0, 0, 224704039330, 298089816850, 361760323090, 444690810130, 517983196690, 0,
  654816134050, 728121033490, 0, 0, 0, 298089816595, 0, 444690732355, 517981955395,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690800980,
  517983049300, 0, 654820059700, 728121020980, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 654815961925, 728120763205, 0, 0, 0, 0,
  0, 0, 517982078230, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591131857255, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662016693880, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696662452105,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 0, 18630613537, 0, 0, 0, 0,
  40926266145, 0, 0, 0, 0, 18162939410, 0, 0, 0,
  0, 40926266130, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 40926253620, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714634833, 0, 1135183713, 0, 0, 0,
  0, 2557891633, 0, 0, 0, 0, 1164413346, 0, 0,
  0, 0, 2587121170, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557890868
]⟩

private def group7_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997927527, group7_pathWords40, 2, [0, 1, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group7_pathWords40.checked 18038997927527 = true from checked_of_cells (cells := group7_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, some w4636, none, none, none, none, none, none,
  some w26, some w2, some w730, some w477, none, none, some w228, some w50, none, none, none, some w25,
  some w1589, some w4635, none, none, some w227, some w56, none, none, none, none, some w27, some w490,
  some w19586, none, some w4424, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w19585, none, none, none,
  none, none, none, none, none, none, none, some w19679, none, none, none, none,
  none, none, none, none, none, none, some w19787, none, none, none, none, none,
  none, none, none, none, none, some w19848, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w209, some w14, some w2252, some w5549, none,
  some w2504, some w141, none, none, none, some w1540, some w15, none, some w851, some w913, some w124, some w142,
  none, none, none, some w5518, some w111, none, some w5260, some w881, some w123, some w93, none, none,
  none, none, some w563, some w82, some w9277, some w5265, some w684, some w1276, none, none, none, none,
  none, some w752, some w86, none, some w13108, some w4186, none, none, none, none, none, none,
  some w7894, some w18715, none, none, none, none, none, none, none, none, none, some w10240,
  some w18934, none, none, none, none, none, none, none, none, none, some w10296, some w19055,
  none, none, none, none, none, none, none, none, none, some w6519, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12460, none, none, none, none,
  some w611, none, none, none, none, none, none, none, none, none, some w6068
]
private def group7_pathWords41 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 444690740545, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 444690813970, 0, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361154255395, 444690732115, 0,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444690731860,
  517982082580, 0, 654820221460, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982082070, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591131918695, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662017676920, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696678180745,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630613537, 23211909921, 27793175873, 32373880129, 0,
  40926263841, 45507564321, 0, 0, 0, 17556871730, 23211909906, 0, 32373953554,
  36344959906, 40926265650, 45507564306, 0, 0, 0, 17556871715, 23211909651, 0,
  32373871699, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373954068, 36344930836, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27793170741, 32373940549, 0, 40925997621, 45507547701, 0, 0, 0,
  0, 0, 0, 32373953558, 36945744918, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946919783, 41376104807, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41394902648, 43542386296,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843151753, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1097304483, 0,
  0, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891348
]⟩

private def group7_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997927695, group7_pathWords41, 3, [2, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group7_pathWords41.checked 18038997927695 = true from checked_of_cells (cells := group7_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, some w100, some w1558, none, some w614, some w11, none, none,
  none, some w2, none, none, some w1117, none, none, some w7025, none, none, none, some w25,
  some w8664, none, some w8038, none, none, some w0, none, none, none, none, some w7, some w490,
  some w6994, none, some w19761, some w67, none, none, none, none, none, some w4, none, none,
  some w8720, some w1177, none, none, none, none, none, none, some w6556, none, none, none,
  none, none, none, none, none, none, none, some w7473, none, none, none, none,
  none, none, none, none, none, none, some w7496, none, none, none, none, none,
  none, none, none, none, none, some w7501, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w14, none, none, none,
  some w2504, some w141, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w73, none, none, none, some w162, some w1506, none, none, none, none,
  none, none, none, none, some w13108, some w4186, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w17239,
  some w1786, none, none, none, some w772, some w2437, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4308, none, none, none, some w17715, some w3383,
  none, none, none, none, none, none, none, none, some w11156, some w7302, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2486
]
private def group7_pathWords42 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 444690813985, 517983061345, 0, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  0, 728120767810, 0, 0, 0, 298089816595, 361491887635, 0, 517982148115,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690731860,
  517983265060, 0, 654815961940, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654816027205, 728120767045, 0, 0, 0, 0,
  0, 0, 517983257110, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591150719335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662318487160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701491144585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211909921, 0, 0, 0,
  40926263841, 45507564321, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909924,
  0, 0, 0, 40926261540, 45507547940, 0, 0, 0, 0,
  0, 0, 0, 0, 40925997621, 45507547701, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1118406497, 1450744353, 0, 0,
  0, 2557891361, 2844222769, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744356, 0, 0, 0, 2587189540, 2844221732, 0, 0, 0,
  0, 0, 0, 0, 0, 2557874741, 2844221749, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736875401
]⟩

private def group7_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997927703, group7_pathWords42, 2, [0, 3, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group7_pathWords42.checked 18038997927703 = true from checked_of_cells (cells := group7_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w4394, none, some w4199, none, some w110, some w13, none, none,
  none, some w2, some w4396, none, some w3562, none, none, some w12, none, none, none, some w25,
  none, none, some w3872, none, none, none, none, none, none, none, some w77, some w490,
  some w31125, none, some w19761, some w33008, none, none, none, none, none, some w66, none, none,
  some w4652, some w3332, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w14, none, none, none,
  some w80, some w141, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w264, none, none, none, some w7942, some w5599, none, none, none, none,
  none, none, none, none, some w13108, some w4186, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9966,
  some w1786, none, none, none, some w772, some w2437, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724, none, none, none, some w14694, some w11239,
  none, none, none, none, none, none, none, none, some w11156, some w7302, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2486
]
private def group7_pathWords43 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361627223905, 0, 517982078305, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 361760323090, 0, 517983196690, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 517981955395,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  517981955380, 0, 654815961940, 728120763220, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 654815961925, 728120763205, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211909921, 0, 0, 0,
  40926266145, 45507564321, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  0, 0, 0, 40925997620, 45507547700, 0, 0, 0, 0,
  0, 0, 0, 0, 40925997621, 45507547701, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1135183713, 1450744353, 0, 0,
  0, 2557891361, 2844222769, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372, 0, 0, 0, 2557874740, 2844221748, 0, 0, 0,
  0, 0, 0, 0, 0, 2557874741, 2844221749, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736875401
]⟩

private def group7_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997927719, group7_pathWords43, 2, [0, 3, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group7_pathWords43.checked 18038997927719 = true from checked_of_cells (cells := group7_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w974, none, some w59, none, some w614, some w11, none, none,
  some w26, some w2, some w285, none, some w422, none, some w228, some w50, none, none, none, some w25,
  some w8010, none, some w2614, none, some w227, some w0, none, none, none, none, some w27, none,
  some w265, none, none, none, none, none, none, none, none, some w31, some w31133, none,
  some w2700, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w25986, some w209, some w14, some w1249, some w1503, some w188,
  some w79, some w41, none, none, some w17, some w51, some w15, some w1035, some w254, some w607, some w124, some w88,
  none, none, none, some w158, some w111, some w10158, some w2674, some w3994, some w16, some w93, none, none,
  none, none, some w563, some w82, some w1374, some w1143, some w4369, some w546, none, none, none, none,
  none, some w675, some w86, some w4354, some w564, some w1274, none, none, none, none, none, none,
  some w27384, some w90, none, none, none, none, none, none, none, none, none, some w28041,
  some w113, none, none, none, none, none, none, none, none, none, some w28684, some w114,
  none, none, none, none, none, none, none, none, none, some w29088, none, none,
  none, none, none, none, none, none, none, none, none, none, some w9958, none,
  some w1786, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2736
]
private def group7_pathWords44 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361491887665, 0, 517983327265, 0, 654820256305,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 517983327250, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 371390555155, 0, 517981947235,
  0, 654820250275, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  517981943380, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517982131045, 0, 654818550085, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 14621975105, 18630613537, 23211909921, 27793175105, 32373957953, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793174850, 32373957954,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27793171475,
  32373884259, 36945610083, 40926265875, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373880404, 36945606228, 40926159380, 45507555860, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36343259461, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32373883190, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945793895, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376888440, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43554924425, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 913873441, 0, 1450744353, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1450744355
]⟩

private def group7_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997930527, group7_pathWords44, 3, [0, 2, 4]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group7_pathWords44.checked 18038997930527 = true from checked_of_cells (cells := group7_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w704, none, some w2691, none, some w110, some w13, none, none,
  some w26, some w2, some w824, none, some w422, none, some w228, some w12, none, none, none, some w25,
  some w3557, none, some w2614, none, some w227, some w56, none, none, none, none, some w27, none,
  some w265, none, none, none, none, none, none, none, none, some w31, some w31120, none,
  some w2700, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, none, some w14, none, none, none,
  some w80, some w449, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w111, none, none, none, some w123, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w564, some w1274, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w29017, none, none,
  none, none, none, none, none, none, none, none, none, none, some w9958, none,
  some w1786, none, none, none, some w5781, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2736, none, none, none,
  some w611, some w5795, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w5498, some w4131, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4549
]
private def group7_pathWords45 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361691126305, 0, 517982086465, 0, 654820260385,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 0, 517983327250, 0,
  654820250530, 728121033490, 0, 0, 0, 298089816595, 371390554435, 0, 517981947235,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517981943380, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517981946725, 0, 654818550085, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 0, 23211909921, 0, 0, 0,
  40926266145, 45507564593, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 23211909651, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507738505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 913873441, 0, 1450744353, 0, 0,
  0, 2557884961, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1450744355,
  0, 0, 0, 2557891603, 2844222787, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557882693, 2844222277, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719180681
]⟩

private def group7_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997930543, group7_pathWords45, 2, [0, 2, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group7_pathWords45.checked 18038997930543 = true from checked_of_cells (cells := group7_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, some w2691, none, none, none, none, none,
  some w26, some w2, some w4016, none, some w422, none, some w228, some w50, none, none, none, some w25,
  some w3077, none, some w2614, none, some w227, some w56, none, none, none, none, some w27, some w344,
  some w13349, none, some w10443, some w7026, none, none, none, none, none, some w31, none, none,
  some w2700, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, some w1503, some w4162,
  none, none, none, none, some w436, some w51, some w15, none, some w3836, some w607, some w124, some w88,
  none, none, none, some w158, some w111, none, some w18495, some w3994, some w123, some w93, none, none,
  none, none, some w563, some w82, some w10193, some w18716, some w4369, some w546, none, none, none, none,
  none, some w400, some w86, some w4354, some w11485, some w2766, none, none, none, none, none, none,
  some w479, some w90, none, none, none, none, none, none, none, none, none, some w662,
  some w113, none, none, none, none, none, none, none, none, none, some w711, some w114,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2063, none, none, some w5771, none,
  none, none, none, none, none, none, none, none, some w1685
]
private def group7_pathWords46 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 517982086465, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361102805410, 0, 517983327250, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361090352995, 0, 517981947235,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  517982086420, 0, 654818550100, 728120893780, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 654818550085, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 32373957953, 36945749313,
  0, 0, 0, 0, 15729124626, 18630613554, 23211909906, 0, 32373957906,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 18630613539, 23211909651, 0,
  32373871971, 36945610083, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373957908, 36945749268, 40926159380, 45507555860, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36343259461, 40926159381, 45507555861, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413347, 0,
  0, 1985221283, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371284
]⟩

private def group7_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997930575, group7_pathWords46, 3, [2, 3, 6]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group7_pathWords46.checked 18038997930575 = true from checked_of_cells (cells := group7_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w65, some w30150, some w3, none, some w529, some w2691, none, some w31937, some w3333, none, none,
  some w26, some w2, some w4016, some w600, some w422, none, some w228, some w50, none, none, none, some w25,
  some w3077, some w8021, some w2614, none, some w227, some w56, none, none, none, none, some w27, some w109,
  some w2692, none, some w8721, some w580, none, none, none, none, none, some w31, none, none,
  some w2700, some w374, none, none, none, none, none, none, some w31135, none, none, none,
  none, none, none, none, none, none, none, some w31621, none, none, none, none,
  none, none, none, none, none, none, some w32037, none, none, none, none, none,
  none, none, none, none, none, some w32414, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w209, some w14, some w15046, some w1673, some w27748,
  some w8577, some w1037, none, none, none, some w51, some w15, none, some w1270, some w607, some w124, some w88,
  none, none, none, some w158, some w111, none, some w8518, some w3994, some w123, some w176, none, none,
  none, none, some w563, some w82, some w352, some w3996, some w4369, some w546, none, none, none, none,
  none, some w146, some w86, some w4354, some w564, some w897, none, none, none, none, none, none,
  some w159, some w28047, none, none, none, none, none, none, none, none, none, some w200,
  some w28685, none, none, none, none, none, none, none, none, none, some w234, some w29093,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2736, none, none, none,
  none, some w4558, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4326
]
private def group7_pathWords47 : PathTable 10 := ⟨#[
  0, 153168078145, 233951601985, 298089816865, 0, 444690801985, 517982086465, 0, 654818551105,
  728120894785, 0, 0, 251665994770, 298089816850, 361102805410, 444690797650, 517983327250, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361090352995, 444690748435, 517981947235,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  517983326740, 0, 654820156180, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 654818550085, 728120893765, 0, 0, 0, 0,
  0, 0, 517982208310, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591133938535, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662049994360, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 697195259785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613537, 23211909921, 27793171777, 32373957921, 36343260481,
  40926259761, 45507564081, 0, 0, 0, 18630613554, 23211909906, 0, 32373937234,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 18630613539, 23211909651, 0,
  32373888019, 36945610083, 40926265635, 45507564051, 0, 0, 0, 0, 23211909652,
  27793175060, 32373936724, 36946989588, 40926159380, 45507555860, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 36343259461, 40926126405, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36945871158, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41378124647, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43574703736,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1450744355,
  0, 0, 0, 0, 2844222755, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222245
]⟩

private def group7_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997930639, group7_pathWords47, 3, [2, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group7_pathWords47.checked 18038997930639 = true from checked_of_cells (cells := group7_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w30112, some w166, some w3, none, some w4636, some w2691, none, none, none, none, none,
  some w26, some w2, some w4016, some w477, some w422, none, some w228, some w2472, none, none, none, some w25,
  some w3077, some w4635, some w2614, none, some w227, some w56, none, none, none, none, some w27, some w490,
  some w265, none, some w4424, some w397, none, none, none, none, none, some w31, none, none,
  some w2700, some w374, none, none, none, none, none, none, some w31121, none, none, none,
  none, none, none, none, none, none, none, some w31587, none, none, none, none,
  none, none, none, none, none, none, some w32006, none, none, none, none, none,
  none, none, none, none, none, some w32370, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w209, some w14, some w2252, some w5549, some w4162,
  some w2504, some w141, none, none, none, some w51, some w15, none, some w851, some w607, some w3410, some w142,
  none, none, none, some w158, some w111, none, some w5260, some w3994, some w123, some w93, none, none,
  none, none, some w563, some w82, some w1322, some w5265, some w684, some w546, none, none, none, none,
  none, some w752, some w86, some w4354, some w564, some w1274, none, none, none, none, none, none,
  some w862, some w28025, none, none, none, none, none, none, none, none, none, some w1053,
  some w28657, none, none, none, none, none, none, none, none, none, some w1129, some w29018,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2736, none, none, none,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w5498
]
private def group7_pathWords48 : PathTable 10 := ⟨#[
  0, 182946510145, 217592587585, 298089816865, 0, 444690740545, 517982086465, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361102805410, 444690813970, 517983327250, 0,
  654820250530, 728120906770, 0, 0, 0, 298089816595, 361090352995, 444690732115, 517981947235,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444690731860,
  517981943380, 0, 654820221460, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 654818550085, 728120893765, 0, 0, 0, 0,
  0, 0, 517981947190, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129760615, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661983147640, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696125712265,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630613537, 23211909921, 27793175873, 32373880129, 36945749313,
  40926263841, 45507564321, 0, 0, 0, 18630613554, 23211909906, 0, 32373953554,
  36946990098, 40926139410, 45507564306, 0, 0, 0, 18630613539, 23211909651, 0,
  32373871699, 36945610083, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373871444, 36344930836, 40926261780, 45507555860, 0, 0, 0, 0,
  0, 27793170741, 32373940549, 36343259461, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32373871446, 36945610038, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373946727, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43507857016,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1450744355,
  0, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557882693
]⟩

private def group7_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997930767, group7_pathWords48, 3, [2, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group7_pathWords48.checked 18038997930767 = true from checked_of_cells (cells := group7_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w974, none, some w59, none, some w614, some w11, none, none,
  none, some w2, none, none, some w1117, none, none, none, none, none, none, some w25,
  some w8664, none, some w8038, none, none, some w0, none, none, none, none, some w7, none,
  some w401, none, none, none, none, none, none, none, none, some w4, some w15608, none,
  some w8720, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w14, none, some w18497, some w188,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w254, some w1693, none, none,
  none, none, none, some w14905, some w111, none, some w2674, some w18719, some w16, some w92, none, none,
  none, none, some w73, some w22, some w15121, some w1109, some w18891, some w165, none, none, none, none,
  none, some w87, some w21, some w18739, some w160, some w1676, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w23499, some w2736, none, some w17469, none,
  none, none, none, none, none, none, some w4308, none, some w515, none, none, none,
  none, none, none, none, none, none, some w1139
]
private def group7_pathWords49 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361491887665, 0, 517983327265, 0, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  0, 0, 0, 0, 0, 298089816595, 361491887635, 0, 517982148115,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517983310405, 0, 654816027205, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211909921, 0, 32373884257, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  36946666818, 0, 0, 0, 0, 0, 17894503955, 23211909651, 0,
  32373884259, 36945810963, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373956900, 36946712148, 40926001700, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946973253, 40926122565, 45507547717, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1118406499, 1450744355,
  0, 2023367011, 0, 0, 0, 0, 0, 0, 0,
  1450744356, 0, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333
]⟩

private def group7_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997931543, group7_pathWords49, 3, [2, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group7_pathWords49.checked 18038997931543 = true from checked_of_cells (cells := group7_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w704, none, some w4199, none, some w110, some w13, none, none,
  none, some w2, some w4396, none, some w3562, none, none, some w12, none, none, none, some w25,
  none, none, some w3872, none, none, none, none, none, none, none, some w77, none,
  some w401, none, none, none, none, none, none, none, none, some w66, some w31124, none,
  some w4652, some w3332, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3821, some w14, none, some w8523, some w526,
  some w80, some w449, none, none, some w183, some w6889, some w15, none, none, some w6484, some w85, some w204,
  none, none, none, some w158, some w111, none, none, some w7374, none, none, none, none,
  none, none, some w264, some w168, some w27377, some w1109, some w7942, some w5599, none, none, none, none,
  none, some w308, some w169, some w28028, some w4806, some w5052, none, none, none, none, none, none,
  some w336, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9966,
  some w1786, none, some w3130, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724, none, some w1788, none, none, none,
  none, none, none, none, none, none, some w4542
]
private def group7_pathWords50 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361691126305, 0, 517982078305, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 361760323090, 0, 517983196690, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 517981955395,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517983049300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517981954885, 0, 654815961925, 728120763205, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18093742625, 23211909921, 0, 32373949793, 36344969761,
  40926266145, 45507564593, 0, 0, 14049315234, 18162939410, 23211909906, 0, 0,
  36946859538, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 36945618243, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373872180, 36946712148, 40925997620, 45507547700, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945617733, 40925995845, 45507547973, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1135183713, 1450744353, 0, 1985231393,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372, 0, 2023366964, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023367493
]⟩

private def group7_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997931559, group7_pathWords50, 3, [0, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group7_pathWords50.checked 18038997931559 = true from checked_of_cells (cells := group7_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w137, none, none, none, some w110, some w13, none, none,
  some w26, some w2, some w136, none, none, none, some w228, some w12, none, none, none, some w25,
  some w744, none, none, none, some w227, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w833, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2071, some w2439, none, none, none, none, none,
  some w80, some w1275, none, none, some w1478, none, none, none, none, none, some w85, some w1349,
  none, none, none, none, none, none, none, none, some w123, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, some w23388, some w11049, none,
  none, none, none, none, some w4122, some w9192, none, none, some w23410, none, none, none,
  none, none, some w8432, some w2964, none, none, none, none, none, none, none, none,
  some w611, some w6087, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w12642
]
private def group7_pathWords51 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 362514326305, 0, 0, 0, 654820260385,
  728121033505, 0, 0, 251665994770, 298089816850, 362514326290, 0, 0, 0,
  654820250530, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157105, 14067210785, 0, 0, 0, 0, 0,
  40926266145, 45507560225, 0, 0, 15729124370, 0, 0, 0, 0,
  0, 40926266130, 45507560210, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714634817, 983070273, 0, 0, 0, 0,
  0, 2557887265, 2844222513, 0, 0, 879200674, 0, 0, 0,
  0, 0, 2557887250, 2844222482, 0, 0, 0, 0, 0,
  0, 0, 0, 2557891603, 2844222483, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719246217
]⟩

private def group7_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997934639, group7_pathWords51, 2, [0, 1, 2, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group7_pathWords51.checked 18038997934639 = true from checked_of_cells (cells := group7_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w137, some w2906, some w31130, none, some w110, some w13, none, none,
  some w7438, some w2, some w136, some w1491, some w31143, none, some w19765, some w12, none, none, none, some w25,
  some w744, some w2005, some w31123, none, some w19764, some w10483, none, none, none, none, some w77, some w344,
  some w5072, none, some w2917, some w1781, none, none, none, none, none, some w66, some w1405, none,
  some w31941, some w33010, none, none, none, none, none, none, some w4200, none, none, none,
  none, none, none, none, none, none, none, some w4648, none, none, none, none,
  none, none, none, none, none, none, some w4653, none, none, none, none, none,
  none, none, none, none, none, some w4657, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1463, some w111, none, none, none, some w15302, none, none, none,
  none, none, some w264, none, none, none, some w3545, none, none, none, none, none,
  none, none, none, none, some w28601, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9971, some w2736, none, none, none,
  some w17672, none, none, none, none, none, some w1724, none, none, none, some w5220, none,
  none, none, none, none, none, none, none, none, some w24728
]
private def group7_pathWords52 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 362514326305, 444690740305, 517982078545, 0, 654820260385,
  728121033505, 0, 0, 251665990930, 298089816850, 362514326290, 444690810130, 517983200530, 0,
  654819267490, 728121033490, 0, 0, 0, 298089816595, 362514326035, 444690732355, 517981951555,
  0, 654819267235, 728120971555, 0, 0, 0, 0, 371390554420, 444690800980,
  517983049060, 0, 654820059700, 728121020980, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 0, 654819172885, 728120963605, 0, 0, 0, 0,
  0, 0, 517983049030, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147390055, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265218680, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700638848905,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 18916942355, 23211909651, 0,
  0, 0, 40926204195, 0, 0, 0, 0, 0, 23211909684,
  0, 0, 0, 40926253620, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 40926196245, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1182308899, 1450744355,
  0, 0, 0, 2557887763, 0, 0, 0, 0, 0,
  1450744372, 0, 0, 0, 2557890868, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557887253
]⟩

private def group7_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997934695, group7_pathWords52, 2, [2, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group7_pathWords52.checked 18038997934695 = true from checked_of_cells (cells := group7_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w11629, some w5879, some w3, some w137, some w4636, some w31131, none, some w15668, some w2624, none, none,
  some w26, some w2, some w136, some w477, some w9442, none, some w228, some w2623, none, none, none, some w25,
  some w744, some w4635, some w31122, none, some w227, some w56, none, none, none, none, some w27, some w490,
  some w5071, none, some w4424, some w397, none, none, none, none, none, some w31, some w833, none,
  some w31939, some w11788, none, none, none, none, none, none, some w4852, none, none, none,
  none, none, none, none, none, none, none, some w5342, none, none, none, none,
  none, none, none, none, none, none, some w5351, none, none, none, none, none,
  none, none, none, none, none, some w5364, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1463, some w111, none, none, none, some w123, none, none, none,
  none, none, some w563, none, none, none, some w684, none, none, none, none, none,
  none, none, none, none, some w15301, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9971, some w2736, none, none, none,
  some w611, none, none, none, none, none, some w9100, none, none, none, some w6068, none,
  none, none, none, none, none, none, none, none, some w24726
]
private def group7_pathWords53 : PathTable 10 := ⟨#[
  0, 182946514225, 228815575585, 298089816865, 362514326305, 444690740545, 517982082625, 0, 654819277345,
  728120972065, 0, 0, 251665994770, 298089816850, 362514326290, 444690813970, 517983265810, 0,
  654820250530, 728120972050, 0, 0, 0, 298089816595, 362514326035, 444690732115, 517981947475,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444690731860,
  517981943140, 0, 654820221460, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 0, 654819011125, 728120955445, 0, 0, 0, 0,
  0, 0, 517981943110, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129695335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982103160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696109000585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 18916942355, 23211909651, 0,
  0, 0, 40926265635, 0, 0, 0, 0, 0, 23211909652,
  0, 0, 0, 40926261780, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 40926188085, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1182308899, 1450744355,
  0, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  1403619172, 0, 0, 0, 2557891348, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557886773
]⟩

private def group7_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997934863, group7_pathWords53, 2, [2, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group7_pathWords53.checked 18038997934863 = true from checked_of_cells (cells := group7_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w11629, some w1, some w3, some w137, some w100, some w3873, none, some w15668, some w2624, none, none,
  none, some w2, some w136, none, none, none, none, some w2623, none, none, none, some w25,
  some w744, none, none, none, none, some w0, none, none, none, none, some w7, some w490,
  some w5071, none, none, some w67, none, none, none, none, none, some w4, some w211, none,
  none, some w3012, none, none, none, none, none, none, some w4852, none, none, none,
  none, none, none, none, none, none, none, some w5342, none, none, none, none,
  none, none, none, none, none, none, some w5351, none, none, none, none, none,
  none, none, none, none, none, some w5364, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w599, some w340, some w14, none, some w281, some w7379,
  some w5032, some w141, none, none, some w17, some w359, some w15, some w373, some w6922, none, some w4807, some w142,
  none, none, none, some w1463, some w111, some w2597, some w18498, none, some w16, some w445, none, none,
  none, none, some w73, some w22, some w1322, some w9308, some w162, some w365, none, none, none, none,
  none, some w752, some w21, some w871, some w5031, some w4388, none, none, none, none, none, none,
  some w321, some w7922, none, none, none, none, none, none, none, none, none, some w376,
  some w10283, none, none, none, none, none, none, none, none, none, some w509, some w8593,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4308, none, some w515, none, none, none,
  none, none, none, none, none, none, some w9128
]
private def group7_pathWords54 : PathTable 10 := ⟨#[
  0, 182946514225, 251665994785, 298089816865, 362514326305, 444690813985, 517983265825, 0, 654819277345,
  728120972065, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 728120972050, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690731860,
  517981943140, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 0, 728120959285, 0, 0, 0, 0,
  0, 0, 517981943110, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129695335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982103160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696109000585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 15729124385, 18916942625, 23211909921, 0, 32373953569, 36946928673,
  40926204705, 45507564321, 0, 0, 15729124674, 18916942610, 23211909906, 27793175874, 32373954114,
  0, 40926204690, 45507564306, 0, 0, 0, 18916942355, 23211909651, 27793171539,
  32373884499, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 32373871444, 36945605988, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793170741, 32373936709, 36946650213, 40926191925, 45507559989, 0, 0, 0,
  0, 0, 0, 32373936710, 36945605958, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41373881447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43506812536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744356, 0, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023366965
]⟩

private def group7_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997934871, group7_pathWords54, 3, [3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group7_pathWords54.checked 18038997934871 = true from checked_of_cells (cells := group7_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w137, none, some w4199, none, some w110, some w13, none, none,
  none, some w2, some w136, none, some w3562, none, none, some w12, none, none, none, some w25,
  some w744, none, some w3872, none, none, none, none, none, none, none, some w77, none,
  some w401, none, none, none, none, none, none, none, none, some w66, some w5334, none,
  some w4652, some w3332, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2071, some w2439, some w340, some w14, none, some w27380, some w526,
  some w80, some w1275, none, none, some w183, some w359, some w15, none, some w27395, some w6484, some w85, some w1349,
  none, none, none, some w1463, some w111, none, some w27378, some w7374, none, none, none, none,
  none, none, some w264, some w168, some w2890, some w1109, some w7942, some w5599, none, none, none, none,
  none, some w308, some w169, some w10208, some w4806, some w5052, none, none, none, none, none, none,
  some w1847, some w174, none, none, none, none, none, none, none, none, none, some w1979,
  some w167, none, none, none, none, none, none, none, none, none, some w2171, some w161,
  none, none, none, none, none, none, none, none, none, some w2396, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7771,
  some w1786, none, some w3130, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724, none, some w1788, none, none, none,
  none, none, none, none, none, none, some w4542
]
private def group7_pathWords55 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 362514326305, 0, 517982078305, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 517983196690, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 517981955395,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517983049300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517983049285, 0, 654815961925, 728120763205, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157105, 14067210785, 18916942625, 23211909921, 0, 32373879905, 36344969761,
  40926266145, 45507560225, 0, 0, 14049315234, 18916942610, 23211909906, 0, 32373949970,
  36946859538, 40926266130, 45507560210, 0, 0, 0, 18916942355, 23211909651, 0,
  32373872195, 36945618243, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373872212, 36946712148, 40925997620, 45507547700, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36340671301, 40925995845, 45507547973, 0, 0, 0,
  0, 0, 0, 32373871430, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605735, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877880, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506755465, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1182308897, 1450744353, 0, 1985231393,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372, 0, 2023366964, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023367493
]⟩

private def group7_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997935655, group7_pathWords55, 3, [0, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group7_pathWords55.checked 18038997935655 = true from checked_of_cells (cells := group7_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, some w137, none, some w2691, none, none, none, none, none,
  some w26, some w2, some w136, none, some w422, none, some w228, some w50, none, none, none, some w25,
  some w744, none, some w2614, none, some w227, some w56, none, none, none, none, some w27, none,
  some w265, none, none, none, none, none, none, none, none, some w31, some w6555, none,
  some w2700, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w340, some w14, none, some w1503, some w4162,
  none, none, none, none, some w1478, some w359, some w15, none, some w7358, some w607, some w124, some w88,
  none, none, none, some w1463, some w111, none, some w18493, some w3994, some w123, some w93, none, none,
  none, none, some w563, some w82, some w1374, some w1143, some w4369, some w546, none, none, none, none,
  none, some w675, some w86, some w4354, some w564, some w1274, none, none, none, none, none, none,
  some w1420, some w90, none, none, none, none, none, none, none, none, none, some w1645,
  some w113, none, none, none, none, none, none, none, none, none, some w1768, some w114,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, none, some w9958, none,
  some w1786, none, some w17474, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2736, none, some w5771, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w8401
]
private def group7_pathWords56 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 362514326305, 0, 517982086465, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 0, 517983327250, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 362514326035, 0, 517981947235,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517981943380, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517981943365, 0, 654818550085, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18916942625, 23211909921, 0, 32373957953, 36945749313,
  0, 0, 0, 0, 15729124370, 18916942610, 23211909906, 0, 32373957650,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 18916942355, 23211909651, 0,
  32373871715, 36945610083, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373880404, 36945606228, 40926159380, 45507555860, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36343259461, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572600, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 913873441, 0, 1450744353, 0, 2023372353,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1450744355,
  0, 1985221283, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1983521093
]⟩

private def group7_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997938703, group7_pathWords56, 3, [0, 2, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group7_pathWords56.checked 18038997938703 = true from checked_of_cells (cells := group7_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w59, none, some w614, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, some w25,
  some w744, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w265, none, none, none, none, none, none, none, none, some w4, some w6555, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, none, some w2211, some w188,
  some w79, some w41, none, none, some w17, some w359, some w15, none, some w254, none, none, none,
  none, none, none, some w1463, some w111, none, some w2674, none, some w16, some w445, none, none,
  none, none, some w73, some w22, some w1374, some w1143, none, some w165, none, none, none, none,
  none, some w87, some w21, some w10230, some w160, some w475, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7771,
  some w1786, none, some w6395, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4308, none, some w515, none, none, none,
  none, none, none, none, none, none, some w1139
]
private def group7_pathWords57 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983327265, 0, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517981943380, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517981943365, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 0, 32373957665, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 32373957954,
  0, 0, 0, 0, 0, 0, 18916942355, 23211909651, 0,
  32373884259, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 32373880404, 36945606228, 0, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36945606213, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1182308897, 1450744353, 0, 1985227313,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744356, 0, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333
]⟩

private def group7_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997938711, group7_pathWords57, 3, [0, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group7_pathWords57.checked 18038997938711 = true from checked_of_cells (cells := group7_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w137, none, none, none, some w110, some w13, none, none,
  none, some w2, some w136, none, none, none, none, some w12, none, none, none, some w25,
  some w744, none, none, none, none, none, none, none, none, none, some w77, none,
  some w265, none, none, none, none, none, none, none, none, some w66, some w6555, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2071, some w2439, some w340, some w14, none, none, some w526,
  some w80, some w1275, none, none, some w183, some w359, some w15, none, none, none, some w85, some w1349,
  none, none, none, some w1463, some w111, none, none, none, none, none, none, none,
  none, none, some w264, some w168, some w1374, some w1143, none, none, none, none, none, none,
  none, some w308, some w169, some w10230, none, none, none, none, none, none, none, none,
  some w1847, some w174, none, none, none, none, none, none, none, none, none, some w1979,
  some w167, none, none, none, none, none, none, none, none, none, some w2171, some w161,
  none, none, none, none, none, none, none, none, none, some w2396, none, none,
  none, none, none, none, none, none, none, none, none, some w5479, none, some w7771,
  some w1786, none, none, none, none, none, none, none, none, some w3257, some w829, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724
]
private def group7_pathWords58 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 362514326305, 0, 0, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517981943365, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157105, 14067210785, 18916942625, 23211909921, 0, 0, 36344969761,
  40926266145, 45507560225, 0, 0, 14049315234, 18916942610, 23211909906, 0, 0,
  0, 40926266130, 45507560210, 0, 0, 0, 18916942355, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373880404, 36945606228, 0, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945606213, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871430, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605735, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877880, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506755465, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714634801, 0, 1182308897, 1450744353, 0, 0,
  0, 0, 0, 0, 0, 0, 1182308914, 1450744370, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372
]⟩

private def group7_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997938727, group7_pathWords58, 3, [0, 1, 3, 4]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group7_pathWords58.checked 18038997938727 = true from checked_of_cells (cells := group7_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w1370, none, some w1125, some w614, some w11, none, none,
  some w26, some w2, some w285, some w845, none, some w745, some w228, some w50, none, none, none, some w25,
  some w8010, some w4021, none, some w3716, some w227, some w0, none, none, none, none, some w27, none,
  none, some w311, none, none, none, none, none, none, none, some w31, none, some w13385,
  none, none, none, none, none, none, none, none, some w34, none, some w4421, some w789,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w17, none, none, some w1035, none, none, some w124, some w88,
  none, none, none, none, none, some w10158, none, none, some w16, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1200, some w1390, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w23475, none, none, some w312,
  none, none, some w398, some w14758, none, none, none, none, none, some w1385, none, none,
  some w611, some w14744, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165, some w11235, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w14761
]
private def group7_pathWords59 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 434902833265, 0, 591147587185, 654820256305,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 434890119730, 0, 591146739010,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 371390555155, 434910103315, 0,
  591132976915, 654820250275, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147571045, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654734664790, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15729124674, 0, 0, 27793174850, 0,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 0, 27793171475,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 40920884310, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983068994, 0, 0, 1737073426,
  0, 0, 2557891602, 2736219458, 0, 0, 0, 0, 0,
  1737073171, 0, 0, 2557891603, 2722457363, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270, 2844202070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737051529
]⟩

private def group7_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997959199, group7_pathWords59, 2, [1, 2, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group7_pathWords59.checked 18038997959199 = true from checked_of_cells (cells := group7_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w3865, some w3182, none, some w2697, some w110, some w13, none, none,
  some w26, some w2, some w824, some w1982, none, some w1880, some w228, some w12, none, none, none, some w25,
  some w3557, some w1527, none, some w2512, some w227, some w56, none, none, none, none, some w27, none,
  none, some w311, none, none, none, none, none, none, none, some w31, none, some w31604,
  none, none, none, none, none, none, none, none, some w34, none, some w3567, some w2406,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w183, none, none, some w1845, none, none, some w85, some w88,
  none, none, none, none, none, some w15041, none, none, some w123, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3164, some w3176, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w23402, none, none, some w312,
  none, none, some w398, some w6868, none, none, none, none, none, some w1385, none, none,
  some w611, some w24962, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165, some w11235, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w24978
]
private def group7_pathWords60 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390554945, 434918561905, 0, 591131858545, 654820260385,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 434926880530, 0, 591149754130,
  654820250530, 728121033490, 0, 0, 0, 298089816595, 371390554435, 434890119715, 0,
  591129961795, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591131842405, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654733620310, 728115590230, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 14049315234, 0, 0, 27793175570, 0,
  0, 40926266130, 45507564562, 0, 0, 0, 0, 0, 27793170755,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 40920822870, 45507228758, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 873957794, 0, 0, 1737073426,
  0, 0, 2557891602, 2739234578, 0, 0, 0, 0, 0,
  1737073171, 0, 0, 2557891603, 2719442243, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270, 2844202070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2721322889
]⟩

private def group7_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997959215, group7_pathWords60, 2, [1, 2, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group7_pathWords60.checked 18038997959215 = true from checked_of_cells (cells := group7_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, none, some w1125, some w614, some w11, none, none,
  none, some w2, none, some w661, none, some w745, none, none, none, none, none, some w25,
  none, some w3078, none, some w3716, none, some w0, none, none, none, none, some w7, some w13316,
  none, some w311, some w3197, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w19686, some w4421, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, none, some w15045, none, none,
  some w79, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w22, none, none, some w1225, some w1131, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1200, some w1390, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w15396, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9963,
  none, some w149, none, none, some w193, some w5225, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, some w2431, some w2740,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612, some w17784, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25009
]
private def group7_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 0, 591147587185, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 591146739010,
  0, 0, 0, 0, 0, 298089816595, 0, 444690744595, 0,
  591132976915, 0, 728121033235, 0, 0, 0, 0, 371390558500, 434186593060,
  0, 591147398740, 654820063780, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591147585910, 654734664790, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 0, 27793171537, 0, 0,
  40926265905, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793174820, 0, 0, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 40920884310, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793061769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1111136369, 0, 1737073441, 0,
  0, 2557891617, 2737067633, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 2557890852, 2844201764, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830, 2737066358, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2722437001
]⟩

private def group7_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997959255, group7_pathWords61, 2, [0, 3, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group7_pathWords61.checked 18038997959255 = true from checked_of_cells (cells := group7_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w2906, none, some w2697, some w110, some w13, none, none,
  none, some w2, none, some w1491, none, some w1880, none, some w12, none, none, none, some w25,
  none, some w2005, none, some w2512, none, none, none, none, none, none, some w77, some w30532,
  none, some w311, some w2917, some w1781, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w31606, some w3567, some w2406,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, none, some w6459, none, none,
  some w80, some w449, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w168, none, none, some w3545, some w3550, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3164, some w3176, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w29055, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w12464,
  none, some w149, none, none, some w2163, some w10057, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1841, none, none, some w5220, some w9189,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1670, some w24979, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25147
]
private def group7_pathWords62 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690740305, 0, 591131858545, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 444690810130, 0, 591149754130,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 444690732355, 0,
  591129961795, 0, 0, 0, 0, 0, 0, 371390554420, 434186592820,
  0, 591147398740, 654820059700, 728121020980, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591131857270, 654733620310, 728115590230, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 0, 27793175633, 0, 0,
  40926266145, 45507564593, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793170740, 0, 0, 40926253620, 45507563828, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 40920822870, 45507228758, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541403529, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1126865009, 0, 1737073441, 0,
  0, 2557891633, 2721338993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073204, 0, 0, 2557890868, 2844201524, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2585867350, 2721337718, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739214217
]⟩

private def group7_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997959271, group7_pathWords62, 2, [0, 3, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group7_pathWords62.checked 18038997959271 = true from checked_of_cells (cells := group7_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group7_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, some w4636, none, none, none, none, none, none,
  some w26, some w2, none, some w477, none, none, some w228, some w50, none, none, none, some w25,
  none, some w1527, none, none, some w227, some w56, none, none, none, none, some w27, some w30538,
  none, some w31611, some w4424, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w31610, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w209, some w14, some w2252, some w5549, some w28037,
  some w2504, some w141, none, none, some w25960, some w4563, some w15, some w4569, some w851, some w4796, some w124, some w142,
  none, none, none, some w158, some w111, some w3655, some w5260, some w18712, some w123, some w93, none, none,
  none, none, some w563, some w82, some w1322, some w5265, some w684, some w1276, none, none, none, none,
  none, some w752, some w86, some w958, none, none, none, none, none, none, none, none,
  some w862, some w90, some w18870, some w5877, none, none, none, none, none, none, none, some w28035,
  some w113, none, none, none, none, none, none, none, none, none, some w28674, some w114,
  none, none, none, none, none, none, none, none, none, some w29065, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w11043, none, none, some w312,
  none, none, none, none, none, none, none, none, none, some w1385
]
private def group7_pathWords63 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 444690740545, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690813970, 0, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 434890119715, 0,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 434641667860,
  0, 591131928340, 654820221460, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591131918710, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630613537, 23211909921, 27793175873, 32373880129, 36945745521,
  40926263841, 45507564321, 0, 0, 14295730594, 18583488274, 23211909906, 27173422866, 32373953554,
  36946929426, 40926265650, 45507564306, 0, 0, 0, 18630613539, 23211909651, 27180632483,
  32373871699, 36945622611, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373871444, 36344930836, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27793170741, 32373940549, 36946712421, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36946711638, 40920851286, 45507224406, 0, 0,
  0, 0, 0, 0, 0, 36945744919, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376104824, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43542386569, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 895977890, 0, 0, 1737073426,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1737073171
]⟩

private def group7_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997959439, group7_pathWords63, 3, [1, 2, 5]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group7_pathWords63.checked 18038997959439 = true from checked_of_cells (cells := group7_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch22 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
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
  none, some w9, some w1, some w3, none, some w100, none, some w1125, some w614, some w11, none, none,
  none, some w2, none, none, none, some w745, none, none, none, none, none, some w25,
  none, some w4021, none, some w3716, none, some w0, none, none, none, none, some w7, some w6981,
  none, some w7002, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w10435, some w4421, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1090, some w209, none, some w18264, none, none,
  none, some w141, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w158, none, some w2597, none, none, none, some w92, none, none,
  none, none, none, some w22, none, none, none, some w365, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5877, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w12454, some w23497,
  none, some w149, none, none, none, some w2437, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12463, none, some w1385, none, none,
  none, some w14744, none, none, none, none, none, some w472, none, none, none, some w8442,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w8461
]
private def group8_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 591147587185, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 0, 0, 0, 0, 298089816595, 0, 434910103315, 0,
  591132976915, 0, 728121033235, 0, 0, 0, 0, 371390558500, 434774765860,
  0, 591150870820, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591150719350, 654734664790, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 14335646241, 18630613537, 0, 27165104241, 0, 0,
  0, 45507564321, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 18630613539, 0, 27793171539,
  0, 0, 0, 45507564579, 0, 0, 0, 0, 0,
  27793174820, 0, 0, 0, 45507564324, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507224406, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 975459953, 1118000753, 0, 1737073441, 0,
  0, 0, 2844222769, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1118406419, 0,
  1737073171, 0, 0, 0, 2722457363, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2740351268, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844201814
]⟩

private def group8_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997959447, group8_pathWords0, 2, [0, 2, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group8_pathWords0.checked 18038997959447 = true from checked_of_cells (cells := group8_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w3182, none, some w2697, some w110, some w13, none, none,
  none, some w2, none, some w1982, none, some w1880, none, some w12, none, none, none, some w25,
  none, none, none, some w2512, none, none, none, none, none, none, some w77, some w490,
  none, some w31597, none, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w3567, some w2406,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w209, some w14, some w18264, none, some w526,
  some w80, some w141, none, none, some w183, some w4563, some w15, some w4569, none, some w4796, some w85, some w142,
  none, none, none, some w158, some w111, none, none, some w18712, some w4812, none, none, none,
  none, none, some w264, some w168, some w1322, some w2296, some w28666, some w30021, none, none, none, none,
  none, some w752, some w169, some w958, some w13099, some w3691, none, none, none, none, none, none,
  some w862, some w174, some w18870, some w5877, none, none, none, none, none, none, none, some w1053,
  some w167, none, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, some w12446, none, some w12464,
  none, none, none, some w250, none, none, none, none, none, some w9092, none, none,
  none, some w1021, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6856
]
private def group8_pathWords1 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434918561905, 0, 591131858545, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 434926880530, 0, 591149754130,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  591129961795, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  0, 591129961780, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654733620310, 728115590230, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630613537, 23211909921, 27165104241, 0, 36344969761,
  40926266145, 45507564321, 0, 0, 14049315234, 18583488274, 23211909906, 27173422866, 0,
  36946929426, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 36945622611, 41374147907, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373871444, 36945622612, 41374147892, 45507224404, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 36946712421, 40920851269, 45507224389, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 40920851286, 45507224406, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 708073073, 0, 1126865009, 0, 0, 0,
  2271560481, 0, 0, 0, 0, 0, 1135183634, 0, 0,
  0, 2271560466, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2309100372
]⟩

private def group8_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997959463, group8_pathWords1, 3, [0, 1, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group8_pathWords1.checked 18038997959463 = true from checked_of_cells (cells := group8_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, some w1370, some w1558, some w1125, some w614, some w11, none, none,
  some w15513, some w2, none, none, some w1117, some w745, none, none, none, none, none, some w25,
  some w8664, some w4021, some w8038, some w3716, some w31891, some w0, none, none, none, none, some w7, none,
  some w401, some w311, none, none, none, none, none, none, none, some w4, none, none,
  some w8720, some w1177, none, none, none, none, none, none, some w5, none, some w4421, some w789,
  none, none, none, none, none, none, none, some w15649, none, none, none, none,
  none, none, none, none, none, none, some w19798, none, none, none, none, none,
  none, none, none, none, none, some w19872, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w111, none, none, none, some w16, some w92, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1709, some w1676, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w29090, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2736, none, none, none,
  some w17693, some w14744, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4317, some w7835, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2486
]
private def group8_pathWords2 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 434902833265, 517983061345, 591147587185, 654820256305,
  728121033265, 0, 0, 251665671490, 298089816850, 0, 0, 517983003970, 591146739010,
  0, 0, 0, 0, 0, 298089816595, 361491887635, 434910103315, 517982148115,
  591132976915, 654737490595, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 591147398740, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654816027205, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654734664790, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591147587095, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662268371320, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700689291145,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 23211909651, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 40925999685, 45507547717, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43559294857, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1450744355,
  0, 0, 0, 2586072595, 2722457363, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557874757, 2844201541, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736875401
]⟩

private def group8_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997960215, group8_pathWords2, 2, [2, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group8_pathWords2.checked 18038997960215 = true from checked_of_cells (cells := group8_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w4394, some w3182, some w4199, some w2697, some w110, some w13, none, none,
  some w30133, some w2, some w4396, some w1982, some w3562, some w1880, some w31892, some w12, none, none, none, some w25,
  none, none, some w3872, some w2512, none, none, none, none, none, none, some w77, none,
  some w401, some w311, none, none, none, none, none, none, none, some w66, none, none,
  some w4652, some w3332, none, none, none, none, none, none, some w74, none, some w3567, some w2406,
  none, none, none, none, none, none, none, some w31607, none, none, none, none,
  none, none, none, none, none, none, some w32024, none, none, none, none, none,
  none, none, none, none, none, some w32398, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w15, none, none, none, some w85, some w204,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4806, some w5052, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w29294, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, none,
  none, none, some w14714, some w6868, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w8429, some w14851, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2486
]
private def group8_pathWords3 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361627223905, 434918561905, 517982078305, 591131858545, 654820260385,
  728121033505, 0, 0, 224782682530, 298089816850, 361760323090, 434926880530, 517983196690, 591149754130,
  654737490850, 728121033490, 0, 0, 0, 298089816595, 0, 0, 517981955395,
  591129961795, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517983049300, 591147398740, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 654815961925, 728120763205, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654733620310, 728115590230, 0, 0, 0,
  0, 0, 0, 0, 591131858455, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662016713080, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696662759305,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 23211909906, 0, 0,
  0, 40926266130, 45507564594, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 40925995845, 45507547973, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43827730313, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 0,
  0, 0, 2587121170, 2739234578, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557875013, 2844201797, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736875401
]⟩

private def group8_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997960231, group8_pathWords3, 2, [1, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group8_pathWords3.checked 18038997960231 = true from checked_of_cells (cells := group8_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, some w2691, none, none, none, none, none,
  some w26, some w2, some w4016, some w845, some w422, none, some w228, some w50, none, none, none, some w25,
  some w3077, some w1527, some w2614, none, some w227, some w56, none, none, none, none, some w27, none,
  some w265, some w311, some w7004, some w3204, none, none, none, none, none, some w31, none, some w11715,
  some w2700, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w11714, none, none, none, none,
  none, none, none, none, none, none, some w11745, none, none, none, none, none,
  none, none, none, none, none, some w11753, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, some w1503, some w4162,
  none, none, none, none, none, some w51, some w15, some w6456, none, some w607, some w124, some w88,
  none, none, none, some w158, some w111, some w3655, none, some w3994, some w123, some w93, none, none,
  none, none, some w563, some w82, some w1374, some w13029, some w4369, some w546, none, none, none, none,
  none, some w675, some w86, some w4354, some w564, some w1274, none, none, none, none, none, none,
  some w725, some w90, none, none, none, none, none, none, none, none, none, some w9322,
  some w11506, none, none, none, none, none, none, none, none, none, some w10300, some w11554,
  none, none, none, none, none, none, none, none, none, some w6520, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, none,
  none, none, some w5784, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w5498, some w24991, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4549
]
private def group8_pathWords4 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 517982086465, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361102805410, 434890119730, 517983327250, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361090352995, 434890119715, 517981947235,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517981943380, 591147398740, 654733620820, 728115590740, 0, 0, 0, 0, 0,
  444690800965, 0, 591131996485, 654818550085, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591131989015, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662018802040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696696182665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 32373957953, 36945749313,
  0, 0, 0, 0, 0, 18630613554, 23211909906, 27180632482, 0,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27180632483,
  0, 36945610083, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373880404, 36945749780, 40926159380, 45507555860, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36343259461, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946990103, 41376175127, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41396027768, 43543511416,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861153673, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 0,
  0, 0, 2587251730, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557882693, 2721476933, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719180681
]⟩

private def group8_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997963279, group8_pathWords4, 3, [1, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group8_pathWords4.checked 18038997963279 = true from checked_of_cells (cells := group8_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w974, some w1370, some w59, some w1125, some w614, some w11, none, none,
  none, some w2, none, none, none, some w745, none, some w3740, none, none, none, some w25,
  none, some w4021, none, some w3716, none, some w0, none, none, none, none, some w7, none,
  some w265, some w311, some w7004, some w3204, none, none, none, none, none, some w4, none, some w3312,
  none, some w18, none, none, none, none, none, none, some w5, none, some w4421, some w789,
  none, none, none, none, none, none, none, some w3086, none, none, none, none,
  none, none, none, none, none, none, some w5087, none, none, none, none, none,
  none, none, none, none, none, some w5092, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w14, some w9227, none, some w188,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w254, none, some w4802, none,
  none, none, none, some w158, some w111, none, some w2674, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1374, some w3844, some w4002, some w165, none, none, none, none,
  none, some w87, some w21, some w958, some w160, some w1241, none, none, none, none, none, none,
  some w96, some w23, some w1200, some w1390, none, none, none, none, none, none, none, some w115,
  some w4614, none, none, none, none, none, none, none, none, none, some w140, some w6175,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9963,
  none, none, none, none, some w2017, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1442, some w2740,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4549
]
private def group8_pathWords5 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361491887665, 434902833265, 517983327265, 591147587185, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 728115668290, 0, 0, 0, 298089816595, 0, 434910103315, 0,
  591132976915, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517981943380, 591147398740, 654733620820, 728115590740, 0, 0, 0, 0, 0,
  444690797125, 0, 591151960645, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654734664790, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591151841815, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662336446840, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701778499465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211909921, 27181881457, 0, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  0, 40920900930, 0, 0, 0, 0, 18630613539, 23211909651, 0,
  32373884259, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373880404, 36946997540, 40920823380, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946712421, 40926122565, 45507228229, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40920884310, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41396027927, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43861156216,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1111136369, 0, 0, 0,
  0, 2587251745, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557882660, 2844201764, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719180681
]⟩

private def group8_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997963287, group8_pathWords5, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group8_pathWords5.checked 18038997963287 = true from checked_of_cells (cells := group8_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w704, some w3182, none, some w2697, some w110, some w13, none, none,
  none, some w2, none, some w1982, none, some w1880, none, some w12, none, none, none, some w25,
  none, none, none, some w2512, none, none, none, none, none, none, some w77, none,
  some w265, some w311, some w7004, some w3204, none, none, none, none, none, some w66, none, some w10432,
  none, none, none, none, none, none, none, none, some w74, none, some w3567, some w2406,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3821, some w14, some w7320, none, some w526,
  some w80, some w449, none, none, some w183, some w51, some w15, none, none, none, some w85, some w204,
  none, none, none, some w158, some w111, none, none, none, some w4812, none, none, none,
  none, none, some w264, some w168, some w1374, some w10231, some w4002, some w10365, none, none, none, none,
  none, some w308, some w169, some w958, some w11501, some w3691, none, none, none, none, none, none,
  some w336, some w174, some w3164, some w3176, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w12464,
  none, none, none, some w250, some w5781, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14624, some w11161, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4319
]
private def group8_pathWords6 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361691126305, 434918561905, 0, 591131858545, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 434926880530, 0, 591149754130,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  591129961795, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 591147398740, 654733620820, 728115590740, 0, 0, 0, 0, 0,
  444690731845, 0, 591129961285, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654733620310, 728115590230, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18093742625, 23211909921, 27182930033, 0, 36344969761,
  40926266145, 45507564593, 0, 0, 14049315234, 18630613554, 23211909906, 0, 0,
  0, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 41374147907, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373880404, 36945622580, 40920823380, 45507229268, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36946712421, 41374147397, 45507224389, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40920822870, 45507228758, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1126865009, 0, 0, 0,
  2271560481, 2557884961, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2266117716, 2585884212, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585867896
]⟩

private def group8_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997963303, group8_pathWords6, 3, [0, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group8_pathWords6.checked 18038997963303 = true from checked_of_cells (cells := group8_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w137, some w3182, none, some w2697, some w110, some w13, none, none,
  none, some w2, some w136, some w1982, none, some w1880, none, some w12, none, none, none, some w25,
  some w744, none, none, some w2512, none, none, none, none, none, none, some w77, none,
  none, some w311, none, none, none, none, none, none, none, some w66, some w1405, some w3310,
  some w31885, some w32973, none, none, none, none, none, none, some w74, none, some w3567, some w2406,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14, some w26637, none, none,
  none, some w1275, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w308, none, none, none, some w3691, none, none, none, none, none, none,
  none, none, none, some w30020, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1786, some w149, none, none, none, some w9192, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w17369, none, none, none, some w14851, none, none,
  none, none, none, none, none, none, none, some w25733
]
private def group8_pathWords7 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 362514326305, 434918561905, 0, 591131858545, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 434926880530, 0, 591149754130,
  0, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  591129961795, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591147398740, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 591147398725, 654733620325, 728115590245, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654733620310, 728115590230, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 23211909921, 26896668785, 0, 0,
  0, 45507560225, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793171269, 0, 0, 0, 45507224389, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507224390, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450744353, 1737073441, 0,
  0, 0, 2844222513, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1729274693, 0, 0, 0, 2844201797, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844201798
]⟩

private def group8_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997967399, group8_pathWords7, 2, [0, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group8_pathWords7.checked 18038997967399 = true from checked_of_cells (cells := group8_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w1981, none, some w107, some w614, some w11, none, none,
  some w26, some w2, some w285, some w3867, none, some w473, some w228, some w50, none, none, none, some w25,
  some w8010, some w2996, none, some w2560, some w227, some w0, none, none, none, none, some w27, none,
  none, some w426, none, none, none, none, none, none, none, some w31, none, some w31617,
  none, none, none, none, none, none, none, none, some w34, none, some w2461, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, some w1249, none, some w1375,
  some w418, some w41, none, none, some w17, some w51, some w15, some w1035, none, some w246, some w1091, some w88,
  none, none, none, some w158, some w111, some w10158, none, some w2149, some w16, some w93, none, none,
  none, none, some w563, some w82, none, some w1522, some w1226, none, none, none, none, none,
  none, some w675, some w86, some w1218, some w3676, some w739, none, none, none, none, none, none,
  some w725, some w90, some w761, some w1434, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1223,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24774
]
private def group8_pathWords8 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 434910103345, 0, 591152960545, 654820256305,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 434885855650, 0, 591152960530,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 371390555155, 434885007475, 0,
  591129761395, 654820250275, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 591129704020, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591132702565, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654775030870, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 27793175105, 0, 36344965681,
  41397146657, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793174850, 0,
  36947060034, 41397146642, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27793171475,
  0, 36945811059, 40926265875, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 36945753684, 41373890132, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36945606501, 40923439429, 45507354949, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271560211, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586055544
]⟩

private def group8_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998057503, group8_pathWords8, 3, [2, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group8_pathWords8.checked 18038998057503 = true from checked_of_cells (cells := group8_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w3865, some w994, none, some w2402, some w110, some w13, none, none,
  some w26, some w2, some w824, some w3867, none, some w473, some w228, some w12, none, none, none, some w25,
  some w3557, some w2996, none, some w2560, some w227, some w56, none, none, none, none, some w27, none,
  none, some w426, none, none, none, none, none, none, none, some w31, none, some w31586,
  none, none, none, none, none, none, none, none, some w34, none, some w2461, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, none, none, none, some w15043, none, none,
  some w80, some w449, none, none, none, none, none, some w1845, none, none, some w85, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w761, some w1434, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, some w23387, none, none,
  none, some w149, none, none, some w2163, some w24993, none, none, none, none, none, some w312,
  none, none, some w398, some w12740, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165, some w8462, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w24952
]
private def group8_pathWords9 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390554945, 434923674145, 0, 591132058945, 654820260385,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 434885855650, 0, 591152960530,
  654820250530, 728121033490, 0, 0, 0, 298089816595, 371390554435, 434885007475, 0,
  591129761395, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591129704020, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591129753445, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654775030870, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 0, 0, 0, 27793171265, 0, 0,
  40926266145, 45507564593, 0, 0, 0, 0, 0, 27793175570, 0,
  0, 40926266130, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714634049, 0, 0, 0, 1737073441, 0,
  0, 2557891633, 2721539393, 0, 0, 0, 0, 0, 1737073426,
  0, 0, 2557891602, 2844210194, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270, 2844210262, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719233929
]⟩

private def group8_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998057519, group8_pathWords9, 2, [0, 1, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group8_pathWords9.checked 18038998057519 = true from checked_of_cells (cells := group8_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, some w2402, none, none, none, none,
  some w26, some w2, none, some w3867, none, some w473, some w228, some w50, none, none, none, some w25,
  none, some w2996, none, some w2560, some w227, some w56, none, none, none, none, some w27, some w344,
  none, some w15645, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w2461, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, some w1902,
  some w4813, none, none, none, some w436, some w51, some w15, some w12848, none, some w3670, some w1091, some w88,
  none, none, none, some w158, some w111, some w10137, none, some w13026, some w123, some w93, none, none,
  none, none, some w563, some w82, some w895, some w11450, some w18936, some w11624, none, none, none, none,
  none, some w400, some w86, some w1218, some w3676, some w739, none, none, none, none, none, none,
  some w479, some w90, some w10272, some w3416, none, none, none, none, none, none, none, some w662,
  some w113, none, none, none, none, none, none, none, none, none, some w711, some w114,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, some w5480, some w2140,
  none, none, none, some w24468, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w23483, none, none, none, some w1295,
  none, none, none, none, none, none, none, none, none, some w6858
]
private def group8_pathWords10 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 591132058945, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434885855650, 0, 591152960530,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 434885007475, 0,
  591129761395, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 591132058900, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654775030870, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 36947060033,
  41376245057, 0, 0, 0, 15729124626, 18630613554, 23211909906, 27132397986, 0,
  36947059986, 41397146642, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27131549811,
  0, 36945614451, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373940564, 36947059988, 41376245012, 45507354964, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36945606501, 40923439429, 45507354949, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 40923439446, 45507354966, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983070289, 1164392993, 0, 0, 0,
  2309191249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1093310579, 0,
  0, 0, 2271559971, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2309169492
]⟩

private def group8_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998057551, group8_pathWords10, 3, [0, 2, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group8_pathWords10.checked 18038998057551 = true from checked_of_cells (cells := group8_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1981, none, some w107, some w614, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w25,
  none, some w3078, none, none, none, some w0, none, none, none, none, some w7, some w30530,
  none, some w3717, some w3197, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w31619, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w26006, some w209, none, some w15045, none, none,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w158, none, some w10137, none, none, none, some w1251, none, none,
  none, none, none, some w22, none, none, none, some w1131, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3416, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w5480, some w2140,
  none, some w149, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2063, none, some w1385, none, none,
  none, some w2166, none, none, none, none, none, some w472, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w11237
]
private def group8_pathWords11 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434910103345, 0, 591152960545, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 444690744595, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 434118367780,
  0, 591152959780, 654820063780, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591132955510, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 14908269649, 18630613537, 0, 27793171537, 0, 0,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 18630613539, 0, 27131549811,
  0, 0, 0, 45507563811, 0, 0, 0, 0, 0,
  27793174820, 0, 0, 0, 45507563812, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507354966, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983070289, 1164392993, 0, 1737073441, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413347, 0,
  1737073171, 0, 0, 0, 2844222739, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209494
]⟩

private def group8_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998057559, group8_pathWords11, 2, [0, 2, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group8_pathWords11.checked 18038998057559 = true from checked_of_cells (cells := group8_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w994, none, none, some w110, some w13, none, none,
  none, some w2, none, some w1491, none, none, none, some w12, none, none, none, some w25,
  none, some w2005, none, none, none, none, none, none, none, none, some w77, some w19452,
  none, some w19678, some w2917, some w1781, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w19677, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w18023, some w4764, some w209, some w14, some w6459, some w6126, some w526,
  some w80, some w449, none, none, some w436, some w51, some w15, some w12848, some w4351, some w3670, some w85, some w15497,
  none, none, none, some w158, some w111, some w10137, some w5820, some w13026, some w7945, some w1251, none, none,
  none, none, some w264, some w168, some w895, some w9288, some w3545, some w3550, none, none, none, none,
  none, some w400, some w169, some w1218, none, none, none, none, none, none, none, none,
  some w479, some w174, some w10272, some w3416, none, none, none, none, none, none, none, some w18708,
  some w167, none, none, none, none, none, none, none, none, none, some w18928, some w161,
  none, none, none, none, none, none, none, none, none, some w19043, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2140,
  none, some w149, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1841
]
private def group8_pathWords12 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434923674145, 0, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 444690810130, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 444690732355, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 434104796980,
  0, 591129831220, 654820059700, 728121020980, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129822070, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434144849, 13599536721, 18630613537, 23211909921, 27793175633, 32373879889, 36344969761,
  40926266145, 45507564593, 0, 0, 15729124626, 18630613554, 23211909906, 27132397986, 32373949714,
  36947059986, 40926266130, 45507364114, 0, 0, 0, 18630613539, 23211909651, 27131549811,
  32373871939, 36945614451, 40926253731, 45507563811, 0, 0, 0, 0, 23211909684,
  27793170740, 32373940564, 36344769076, 40926253620, 45507563828, 0, 0, 0, 0,
  0, 27793175061, 32373871429, 36945606501, 0, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36945605718, 40923439446, 45507354966, 0, 0,
  0, 0, 0, 0, 0, 36945613879, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41374008184, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43508840329, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164392993, 0, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073204
]⟩

private def group8_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998057575, group8_pathWords12, 3, [0, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group8_pathWords12.checked 18038998057575 = true from checked_of_cells (cells := group8_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, some w529, none, some w2402, none, none, none, none,
  some w26, some w2, none, some w600, none, some w473, some w228, some w50, none, none, none, some w25,
  none, some w8021, none, some w2560, some w227, some w56, none, none, none, none, some w27, some w13318,
  none, some w2459, some w8721, some w580, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w13383, some w2461, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w209, some w14, some w6109, some w1572, some w1586,
  some w8577, some w1037, none, none, none, some w51, some w15, none, some w1270, some w913, some w1091, some w88,
  none, none, none, some w158, some w111, none, some w8518, some w881, some w123, some w176, none, none,
  none, none, some w563, some w82, some w352, some w9290, some w5035, some w920, none, none, none, none,
  none, some w146, some w86, some w1218, some w3676, some w739, none, none, none, none, none, none,
  some w159, some w90, some w761, some w1003, none, none, none, none, none, none, none, some w13032,
  some w113, none, none, none, none, none, none, none, none, none, some w18939, some w114,
  none, none, none, none, none, none, none, none, none, some w19059, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2143, some w10033, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w5500
]
private def group8_pathWords13 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 444690801985, 0, 591132058945, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690797650, 0, 591152960530,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 444690748435, 0,
  591129761395, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 434506330900,
  0, 591152960020, 654820156180, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591133938550, 654775030870, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613537, 23211909921, 27156645681, 32373941569, 36947060001,
  40926259761, 45507564081, 0, 0, 0, 18630613554, 23211909906, 0, 32373937234,
  36344959906, 41397146642, 45507564562, 0, 0, 0, 18630613539, 23211909651, 0,
  32373888019, 36344959651, 40926265635, 45507564051, 0, 0, 0, 0, 23211909652,
  27793175060, 32373936724, 36344865556, 41397146132, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 36945606501, 40923439429, 45507354949, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 40922911830, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36945871159, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41378124664, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43574704009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309165654, 2557678166, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586990200
]⟩

private def group8_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998057615, group8_pathWords13, 3, [5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group8_pathWords13.checked 18038998057615 = true from checked_of_cells (cells := group8_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w989, none, none, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w109,
  none, some w426, none, some w1113, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w209, some w14, some w6109, some w1644, some w1586,
  some w80, some w7996, none, none, some w183, some w51, some w15, some w1763, none, none, some w85, some w204,
  none, none, none, some w158, some w111, some w3273, none, none, none, some w176, none, none,
  none, none, some w264, some w168, some w352, some w9309, some w1554, some w2175, none, none, none, none,
  none, some w146, some w169, some w1218, none, none, none, none, none, none, none, none,
  some w159, some w174, none, some w1003, none, none, none, none, none, none, none, some w200,
  some w167, none, none, none, none, none, none, none, none, none, some w234, some w161,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2140,
  none, some w149, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1841
]
private def group8_pathWords14 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690810145, 0, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690797140,
  0, 591129704020, 0, 728121024820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613537, 23211909921, 27156645681, 32373949729, 36947060001,
  40926266145, 45507364129, 0, 0, 14049315234, 18630613554, 23211909906, 27793175634, 0,
  0, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27793171779,
  0, 0, 0, 45507564051, 0, 0, 0, 0, 23211909684,
  27793170740, 32373936724, 36945880884, 40926257460, 45507564084, 0, 0, 0, 0,
  0, 27793174821, 32373871429, 36945606501, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36945605718, 0, 45507351126, 0, 0,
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

private def group8_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998057639, group8_pathWords14, 3, [0, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group8_pathWords14.checked 18038998057639 = true from checked_of_cells (cells := group8_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, some w4636, none, some w2402, none, none, none, none,
  some w26, some w2, none, some w477, none, some w473, some w228, some w50, none, none, none, some w25,
  none, some w4635, none, some w2560, some w227, some w56, none, none, none, none, some w27, some w11661,
  none, some w426, some w4424, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w11712, some w2461, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w5236, some w14, some w5248, some w5549, some w1902,
  some w2504, some w141, none, none, none, some w51, some w15, none, some w851, some w913, some w1091, some w142,
  none, none, none, some w158, some w111, none, some w5260, some w881, some w123, some w93, none, none,
  none, none, some w11288, some w82, some w1322, some w5265, some w684, some w1276, none, none, none, none,
  none, some w752, some w86, some w1218, some w3676, some w739, none, none, none, none, none, none,
  some w862, some w90, some w761, some w1434, none, none, none, none, none, none, none, some w11439,
  some w113, none, none, none, none, none, none, none, none, none, some w15314, some w114,
  none, none, none, none, none, none, none, none, none, some w15367, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6406, some w1165, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6861
]
private def group8_pathWords15 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 444690740545, 0, 591132058945, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690813970, 0, 591152960530,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 444690732115, 0,
  591129761395, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 434723463700,
  0, 591129704020, 654820221460, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591129760630, 654775030870, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18580281889, 23211909921, 27170216481, 32373880129, 36947060033,
  40926263841, 45507564321, 0, 0, 0, 18630613554, 23211909906, 0, 32373953554,
  36344959906, 41397146642, 45507564306, 0, 0, 0, 18630613539, 23211909651, 0,
  32373871699, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 22406603284,
  27793175060, 32373871444, 36344930836, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27793170741, 32373940549, 36945606501, 40923439429, 45507354949, 0, 0, 0,
  0, 0, 0, 32373871446, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36945610039, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373946744, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507857289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309100374, 2586973270, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586007160
]⟩

private def group8_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998057743, group8_pathWords15, 3, [5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group8_pathWords15.checked 18038998057743 = true from checked_of_cells (cells := group8_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w107, some w614, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w490,
  none, some w426, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w5236, some w14, some w5248, some w281, some w1375,
  some w418, some w141, none, none, some w17, some w51, some w15, some w373, none, some w246, none, some w142,
  none, none, none, some w158, some w111, some w2597, none, some w2149, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1322, some w1522, some w162, some w365, none, none, none, none,
  none, some w752, some w21, some w1218, none, some w189, none, none, none, none, none, none,
  some w862, some w23, some w181, some w523, none, none, none, none, none, none, none, some w1053,
  some w35, none, none, none, none, none, none, none, none, none, some w1129, some w37,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2140,
  none, none, none, some w2067, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1476
]
private def group8_pathWords16 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 591152960545, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690731860,
  0, 591129704020, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18580281889, 23211909921, 27170216481, 32373953569, 36344965681,
  41397146657, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 0,
  36947060034, 0, 45507564306, 0, 0, 0, 18630613539, 23211909651, 27793171539,
  0, 36945811059, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373871444, 36945753684, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793170741, 32373936709, 36945606501, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373871446, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164392993, 0, 0, 0,
  2309182497, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271555876
]⟩

private def group8_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998057751, group8_pathWords16, 3, [0, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group8_pathWords16.checked 18038998057751 = true from checked_of_cells (cells := group8_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, some w2402, none, none, none, none,
  some w26, some w2, some w730, some w3867, none, some w473, some w228, some w50, none, none, none, some w25,
  some w1589, some w2996, none, some w2560, some w227, some w56, none, none, none, none, some w27, none,
  some w401, some w426, some w8719, some w3741, none, none, none, none, none, some w31, none, some w9461,
  none, none, none, none, none, none, none, none, some w34, none, some w2461, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, some w1902,
  some w4813, none, none, none, none, some w1540, some w15, none, none, some w913, some w1091, some w88,
  none, none, none, some w5518, some w111, none, none, some w881, some w123, some w93, none, none,
  none, none, some w563, some w82, some w2890, some w15221, some w6491, some w15496, none, none, none, none,
  none, some w675, some w86, some w11448, some w3676, some w739, none, none, none, none, none, none,
  some w725, some w90, some w761, some w1434, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w24466, some w12616, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4755
]
private def group8_pathWords17 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 591132058945, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 434885855650, 0, 591152960530,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361154255395, 434885007475, 0,
  591129761395, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 591129704020, 654775031380, 728117679700, 0, 0, 0, 0, 0,
  444690800965, 0, 591132057925, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654775030870, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 36947060033,
  41376245057, 0, 0, 0, 0, 17556871730, 23211909906, 0, 0,
  36344959906, 41397146642, 45507564562, 0, 0, 0, 17556871715, 23211909651, 0,
  0, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373872212, 36945753620, 40922912340, 45507352148, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36947059013, 40923439429, 45507354949, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2309191188, 2557714964, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586973816
]⟩

private def group8_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998058511, group8_pathWords17, 3, [3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group8_pathWords17.checked 18038998058511 = true from checked_of_cells (cells := group8_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, some w1981, some w1558, some w107, some w614, some w11, none, none,
  none, some w2, none, none, some w1117, none, none, some w8093, none, none, none, some w25,
  some w8664, none, some w8038, none, none, some w0, none, none, none, none, some w7, none,
  some w401, some w426, some w8719, some w3741, none, none, none, none, none, some w4, none, some w7474,
  some w8720, some w1177, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w31620, none, none, none, none,
  none, none, none, none, none, none, some w32035, none, none, none, none, none,
  none, none, none, none, none, some w32410, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w14, none, none, none,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w73, none, none, none, none, some w1506, none, none, none, none,
  none, none, none, none, none, some w189, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2140,
  some w1786, none, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4308, none, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, some w12677
]
private def group8_pathWords18 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 434910103345, 517983061345, 591152960545, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  0, 728117634370, 0, 0, 0, 298089816595, 361491887635, 0, 517982148115,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 591129704020, 654775031380, 728117679700, 0, 0, 0, 0, 0,
  444690797125, 0, 591152943685, 654816027205, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591132975415, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662034584440, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696948701065,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211909921, 0, 0, 0,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909924,
  0, 0, 0, 0, 45507547940, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164392993, 1450744353, 0, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744356, 0, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2742424133
]⟩

private def group8_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998058519, group8_pathWords18, 2, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group8_pathWords18.checked 18038998058519 = true from checked_of_cells (cells := group8_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w4394, some w994, some w4199, none, some w110, some w13, none, none,
  none, some w2, some w4396, none, some w3562, none, none, some w12, none, none, none, some w25,
  none, none, some w3872, none, none, none, none, none, none, none, some w77, none,
  some w401, some w426, some w8719, some w3741, none, none, none, none, none, some w66, none, some w31593,
  some w4652, some w3332, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w31592, none, none, none, none,
  none, none, none, none, none, none, some w32013, none, none, none, none, none,
  none, none, none, none, none, some w32378, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w14, none, some w8523, some w526,
  some w80, some w449, none, none, some w183, some w6889, some w15, some w1725, none, some w6484, some w85, some w204,
  none, none, none, some w158, some w111, none, none, some w7374, none, none, none, none,
  none, none, some w264, some w168, some w2890, some w28029, some w7942, some w5599, none, none, none, none,
  none, some w308, some w169, some w10208, some w4806, some w5052, none, none, none, none, none, none,
  some w336, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w28661, none, none, none, none, none, none, none, none, none, some w455, some w29026,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724, none, none, some w24284, none, none,
  none, none, none, none, none, none, none, some w2111
]
private def group8_pathWords19 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361627223905, 434923674145, 517982078305, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 361760323090, 0, 517983196690, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 517981955395,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517983049300, 591129704020, 654775031380, 728117679700, 0, 0, 0, 0, 0,
  444690731845, 0, 591129899845, 654815961925, 728120763205, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129891895, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661985248120, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696159319945,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211909921, 0, 32373949793, 36344969761,
  40926266145, 45507564593, 0, 0, 14049315234, 18162939410, 23211909906, 27182729634, 0,
  36946859538, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 36945618243, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373872212, 36945618740, 40925997620, 45507547700, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36340671301, 40925995845, 45507547973, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41374078007, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43509957496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372, 0, 0, 2271291956, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309100357
]⟩

private def group8_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998058535, group8_pathWords19, 3, [3, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group8_pathWords19.checked 18038998058535 = true from checked_of_cells (cells := group8_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w65, some w30153, some w3, none, none, some w634, some w2402, some w31914, some w4441, none, none,
  some w26, some w2, some w698, some w3867, some w793, some w473, some w228, some w50, none, none, none, some w25,
  some w609, some w2996, some w10418, some w2560, some w227, some w56, none, none, none, none, some w27, none,
  some w72, some w426, none, some w705, none, none, none, none, none, some w31, none, some w3313,
  some w19762, some w800, none, none, none, none, none, none, some w34, none, some w2461, some w457,
  none, none, none, none, none, none, none, some w31624, none, none, none, none,
  none, none, none, none, none, none, some w32039, none, none, none, none, none,
  none, none, none, none, none, some w32416, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w675, none, none, some w5852, some w739, none, none, none, none, none, none,
  none, none, some w761, some w1434, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w14548, none, none, some w5780, some w11195, none, none,
  none, none, none, none, none, none, some w1165, some w2874, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group8_pathWords20 : PathTable 10 := ⟨#[
  0, 153168078145, 238532322625, 298089816865, 0, 0, 517983069505, 591132058945, 654775051585,
  728117699905, 0, 0, 251665994770, 298089816850, 361107130210, 434885855650, 517982995810, 591152960530,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361086028195, 434885007475, 517982278675,
  591129761395, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 591129704020, 0, 728117618260, 0, 0, 0, 0, 0,
  444690800965, 0, 591152947525, 654817505605, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654775030870, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591135064375, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662068007800, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 697483474825,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793170757, 0, 0, 41397133637, 45507354949, 0, 0, 0,
  0, 0, 0, 0, 0, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1731862853, 0, 0, 2557681989, 2742427973, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270, 2844209446, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group8_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998059535, group8_pathWords20, 2, [4, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group8_pathWords20.checked 18038998059535 = true from checked_of_cells (cells := group8_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w30111, some w166, some w3, none, none, some w2691, some w2402, none, none, none, none,
  some w26, some w2, some w4016, some w3867, some w422, some w473, some w228, some w3452, none, none, none, some w25,
  some w3077, some w2996, some w2614, some w2560, some w227, some w56, none, none, none, none, some w27, none,
  some w265, some w426, none, none, none, none, none, none, none, some w31, none, none,
  some w2700, some w374, none, none, none, none, none, none, some w34, none, some w2461, some w457,
  none, none, none, none, none, none, none, some w31588, none, none, none, none,
  none, none, none, none, none, none, some w32008, none, none, none, none, none,
  none, none, none, none, none, some w32372, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w111, none, none, none, some w123, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w564, some w739, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2736, none, none, none,
  some w611, some w12640, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w5780, some w4761, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4549
]
private def group8_pathWords21 : PathTable 10 := ⟨#[
  0, 182946325825, 217592587585, 298089816865, 0, 0, 517982086465, 591132058945, 0,
  0, 0, 0, 251665994770, 298089816850, 361102805410, 434885855650, 517983327250, 591152960530,
  654820250530, 728117957650, 0, 0, 0, 298089816595, 361090352995, 434885007475, 517981947235,
  591129761395, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517981943380, 591129704020, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 654818550085, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654775030870, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591129761335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661983159160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696125896585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 23211909651, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 40926126405, 45507354949, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1450744355,
  0, 0, 0, 2557891603, 2719241843, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557681989, 2844209477, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719180681
]⟩

private def group8_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998061583, group8_pathWords21, 2, [2, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group8_pathWords21.checked 18038998061583 = true from checked_of_cells (cells := group8_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, some w137, none, none, some w2402, none, none, none, none,
  some w26, some w2, some w136, some w3867, none, some w473, some w228, some w50, none, none, none, some w25,
  some w744, some w2996, none, some w2560, some w227, some w56, none, none, none, none, some w27, none,
  none, some w426, none, none, none, none, none, none, none, some w31, some w833, some w5343,
  some w31912, some w5634, none, none, none, none, none, none, some w34, none, some w2461, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w111, some w26633, none, none, none, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w675, none, none, none, some w739, none, none, none, none, none, none,
  none, none, none, some w8639, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2736, some w1385, none, none,
  none, some w6087, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w14548, none, none, none, some w4761, none, none,
  none, none, none, none, none, none, none, some w25736
]
private def group8_pathWords22 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 362514326305, 0, 0, 591132058945, 0,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 434885855650, 0, 591152960530,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 362514326035, 434885007475, 0,
  591129761395, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591129704020, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 591129704005, 654775030885, 728117679205, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654775030870, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 23211909651, 26863114355,
  0, 0, 0, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793170757, 0, 0, 0, 45507354949, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507354950, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1450744355,
  1737073171, 0, 0, 0, 2844222483, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1731862853, 0, 0, 0, 2844209477, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209478
]⟩

private def group8_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998065679, group8_pathWords22, 2, [2, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group8_pathWords22.checked 18038998065679 = true from checked_of_cells (cells := group8_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w1981, none, some w107, some w614, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, some w25,
  some w744, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w426, none, none, none, none, none, none, none, some w4, some w211, some w5343,
  none, some w1913, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w18257, none, some w2814,
  some w418, some w41, none, none, some w17, some w359, some w15, none, none, some w246, none, none,
  none, none, none, some w1463, some w111, some w2537, none, some w2149, some w16, some w445, none, none,
  none, none, some w73, some w22, none, some w1522, some w1226, none, none, none, none, none,
  none, some w87, some w21, some w13030, some w10285, some w189, none, none, none, none, none, none,
  some w321, some w23, some w181, some w1487, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2140,
  some w12482, none, none, some w751, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4308, none, none, some w6063, none, none,
  none, none, none, none, none, none, none, some w631
]
private def group8_pathWords23 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 434910103345, 0, 591152960545, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591129704020, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591129704005, 0, 728117617765, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 26888210225, 0, 36947059745,
  41397146657, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 0,
  36947060034, 0, 0, 0, 0, 0, 18916942355, 23211909651, 27181881459,
  0, 36945811059, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36945753684, 41373890132, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36945753669, 41373890117, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 40922850390, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164392993, 1416051233, 0, 0,
  2271560241, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744356, 0, 0, 2309191252, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637
]⟩

private def group8_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998065687, group8_pathWords23, 3, [0, 3, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group8_pathWords23.checked 18038998065687 = true from checked_of_cells (cells := group8_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, some w2402, none, none, none, none,
  some w26, some w2, none, some w845, none, some w473, some w228, some w50, none, none, none, some w25,
  none, some w1527, none, some w2560, some w227, some w56, none, none, none, none, some w27, none,
  none, some w311, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w15644, some w2461, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, some w1902,
  some w4813, none, none, none, none, some w51, some w15, some w6456, none, some w913, some w1091, some w88,
  none, none, none, some w158, some w111, some w3655, none, some w881, some w123, some w93, none, none,
  none, none, some w563, some w82, none, some w2296, some w928, none, none, none, none, none,
  none, some w675, some w86, some w18718, some w3676, some w739, none, none, none, none, none, none,
  some w725, some w90, some w761, some w1434, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1385, none, some w1295,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3261
]
private def group8_pathWords24 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 591132058945, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434890119730, 0, 591152960530,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 434890119715, 0,
  591129761395, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591132038230, 654775030870, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 36947060033,
  41376245057, 0, 0, 0, 0, 18630613554, 23211909906, 27180632482, 0,
  36344959906, 41397146642, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27180632483,
  0, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 36945622612, 41391584852, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36945752389, 40923439429, 45507354949, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1737073171, 0, 2271559971, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268206166
]⟩

private def group8_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998090255, group8_pathWords24, 3, [2, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group8_pathWords24.checked 18038998090255 = true from checked_of_cells (cells := group8_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1981, none, some w107, some w614, some w11, none, none,
  none, some w2, none, none, none, some w745, none, none, none, none, none, some w25,
  none, some w4021, none, some w3716, none, some w0, none, none, none, none, some w7, none,
  none, some w311, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w4857, some w4421, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w14, some w9227, none, some w1375,
  some w418, some w41, none, none, some w17, some w51, some w15, none, none, some w246, some w1694, none,
  none, none, none, some w158, some w111, some w2537, none, some w2149, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w2296, some w928, none, none, none, none, none,
  none, some w87, some w21, some w6139, some w13100, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w1390, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w751, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372, some w612, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6413
]
private def group8_pathWords25 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434910103345, 0, 591152960545, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 0, 0, 0, 0, 298089816595, 0, 434910103315, 0,
  591132976915, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591152620630, 654734664790, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211909921, 27181881457, 0, 36344965681,
  41397146657, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36947060034, 41390925122, 0, 0, 0, 0, 18630613539, 23211909651, 27181881459,
  0, 36945811059, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36945622612, 41391584852, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947038789, 40920916549, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2271560241, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586072696
]⟩

private def group8_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998090263, group8_pathWords25, 3, [0, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group8_pathWords25.checked 18038998090263 = true from checked_of_cells (cells := group8_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w994, none, some w2697, some w110, some w13, none, none,
  none, some w2, none, some w1982, none, some w1880, none, some w12, none, none, none, some w25,
  none, none, none, some w2512, none, none, none, none, none, none, some w77, none,
  none, some w311, none, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w11713, some w3567, some w2406,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w14, some w7320, none, some w526,
  some w80, some w449, none, none, some w183, some w51, some w15, some w1725, none, none, some w85, some w204,
  none, none, none, some w158, some w111, none, none, none, some w4812, none, none, none,
  none, none, some w264, some w168, none, some w2296, some w928, none, none, none, none, none,
  none, some w308, some w169, some w11440, some w13099, some w3691, none, none, none, none, none, none,
  some w336, some w174, some w3164, some w3176, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w250, some w2163, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6402, some w1670, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1868
]
private def group8_pathWords26 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434923674145, 0, 591131858545, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 434926880530, 0, 591149754130,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  591129961795, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591147398740, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129949270, 654733620310, 728115590230, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211909921, 27182930033, 0, 36344969761,
  40926266145, 45507564593, 0, 0, 14049315234, 18630613554, 23211909906, 27182729634, 0,
  0, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 41374147907, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36945622612, 41391584852, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945621829, 40920851269, 45507224389, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40920822870, 45507228758, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2271560481, 2557891633, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2266117206, 2585867350, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587121272
]⟩

private def group8_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998090279, group8_pathWords26, 3, [0, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group8_pathWords26.checked 18038998090279 = true from checked_of_cells (cells := group8_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w3865, some w84, none, none, some w110, some w13, none, none,
  some w26, some w2, some w824, some w83, none, none, some w228, some w12, none, none, none, some w25,
  some w3557, some w322, none, none, some w227, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w694,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, none, none, none, none, none,
  some w80, some w449, none, none, some w183, none, none, none, none, none, some w85, some w88,
  none, none, none, none, none, none, none, none, some w123, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, some w6834, some w11042, none,
  none, none, none, none, some w6409, some w1944, none, none, some w4532, none, none, none,
  none, none, some w398, some w4557, none, none, none, none, none, none, none, none,
  some w611, some w8463, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w3517
]
private def group8_pathWords27 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390554945, 434991899425, 0, 0, 654820260385,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 434991899410, 0, 0,
  654820250530, 728121033490, 0, 0, 0, 298089816595, 371390554435, 434991899155, 0,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 0, 0, 0, 0, 0,
  40926266145, 45507564593, 0, 0, 14049315234, 0, 0, 0, 0,
  0, 40926266130, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714634289, 880319009, 0, 0, 0, 0,
  0, 2557753889, 2844214049, 0, 0, 983069714, 0, 0, 0,
  0, 0, 2557891602, 2844214034, 0, 0, 0, 0, 0,
  0, 0, 0, 2557891603, 2844213539, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736867209
]⟩

private def group8_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998188591, group8_pathWords27, 2, [0, 1, 2, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group8_pathWords27.checked 18038998188591 = true from checked_of_cells (cells := group8_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, some w84, none, none, none, none, none, none,
  some w26, some w2, none, some w83, none, none, some w228, some w50, none, none, none, some w25,
  none, some w322, none, none, some w227, some w56, none, none, none, none, some w27, some w344,
  none, some w11719, none, none, none, none, none, none, none, some w31, none, some w694,
  none, none, none, none, none, none, none, none, some w34, some w11718, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, none, some w2251, none, none,
  none, none, none, none, some w14891, some w51, none, some w692, none, none, none, none,
  none, none, none, some w158, none, some w1789, none, none, none, none, none, none,
  none, none, none, some w82, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7756, some w23401, some w2110,
  none, some w149, none, none, none, none, none, none, some w4532, some w3375, none, some w312,
  none, none, none, none, none, none, none, some w9099, none, some w1385, none, none,
  none, none, none, none, none, none, none, some w5211
]
private def group8_pathWords28 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 434991899425, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434991899410, 0, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 591147390580, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147390070, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 0, 27186993697, 0, 0,
  0, 0, 0, 0, 15729116434, 18630613554, 0, 27186993714, 0,
  0, 0, 0, 0, 0, 0, 18630613539, 0, 27186993699,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 598312769, 849971009, 1200202529, 0, 1737073441, 0,
  0, 0, 0, 0, 0, 983069714, 1200202514, 0, 1737073426,
  0, 0, 0, 0, 0, 0, 0, 1200202259, 0,
  1737073171, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073172
]⟩

private def group8_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998188623, group8_pathWords28, 2, [0, 1, 2, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group8_pathWords28.checked 18038998188623 = true from checked_of_cells (cells := group8_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, none, some w7446, none, some w31609, none, some w13, none, none,
  none, some w10376, none, some w30529, none, none, none, some w12, none, none, none, some w25,
  none, some w322, none, some w31591, none, none, none, none, none, none, some w77, some w8678,
  none, some w31601, none, some w1781, none, none, none, none, none, some w66, none, some w967,
  none, none, none, none, none, none, none, none, some w74, some w31600, none, some w32999,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, some w25933, some w209, some w14964, some w2251, some w6126, none,
  some w80, some w449, none, none, some w25914, none, some w26338, none, none, none, some w85, some w15501,
  none, none, none, some w158, some w1120, some w1789, some w5820, none, some w28658, some w15500, none, none,
  none, none, some w264, some w168, some w12944, some w28027, some w3545, some w3550, none, none, none, none,
  none, some w10157, some w169, some w3282, some w2299, some w30051, none, none, none, none, none, none,
  some w9272, some w174, some w28575, some w30050, none, none, none, none, none, none, none, some w28032,
  some w167, none, none, none, none, none, none, none, none, none, some w28672, some w161,
  none, none, none, none, none, none, none, none, none, some w29051, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w14498,
  none, some w6049, none, none, none, some w1944, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1841, none, none, none, some w24976,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w24975
]
private def group8_pathWords29 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 434991899185, 0, 591131866705, 0,
  728121033505, 0, 0, 0, 288121915810, 0, 434115152290, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  591129831235, 0, 0, 0, 0, 0, 0, 371390554420, 444690739540,
  0, 591131661940, 0, 728121020980, 0, 0, 0, 0, 0,
  444690731845, 0, 591129692005, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591131661430, 0, 728118796630, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13599536209, 18630613537, 22675038769, 27186993697, 32373879889, 0,
  40926266145, 45507564593, 0, 0, 13241911714, 0, 21798291874, 0, 0,
  0, 40926266130, 45507432754, 0, 0, 0, 18630613539, 22675038739, 27186993699,
  32373871939, 0, 41374017347, 45507432739, 0, 0, 0, 0, 23211909684,
  27793170740, 32373879124, 36945614452, 40926253620, 45507563828, 0, 0, 0, 0,
  0, 27793171221, 32373871429, 36945741669, 41373878117, 45507424789, 0, 0, 0,
  0, 0, 0, 32373879126, 36945605718, 40924029270, 45507424598, 0, 0,
  0, 0, 0, 0, 0, 36945728839, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41375847544, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43538270089, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1200202289, 0, 1737073201, 0,
  0, 0, 2844214049, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073204, 0, 0, 0, 2721142388, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2721141878
]⟩

private def group8_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17764120281703, group8_pathWords29, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 44
  validPaths := (show group8_pathWords29.checked 17764120281703 = true from checked_of_cells (cells := group8_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells30 : List (Option (WordWitness 10)) := [
  none, none, some w166, some w697, none, some w7446, none, some w31612, none, none, none, none,
  some w5600, some w30187, none, some w30537, none, none, none, some w50, none, none, none, some w25,
  none, some w322, none, some w31590, none, some w56, none, none, none, none, some w5058, some w490,
  none, some w7000, none, some w397, none, none, none, none, none, some w4841, none, some w31599,
  none, none, none, none, none, none, none, none, some w4853, some w6999, none, some w11785,
  none, none, none, none, none, none, none, some w4856, none, none, none, none,
  none, none, none, none, none, none, some w5352, none, none, none, none, none,
  none, none, none, none, none, some w5629, none, none, none, none, none, none,
  none, none, none, none, none, some w9198, some w7842, some w209, some w14964, some w2251, some w5549, none,
  some w28676, some w1335, none, none, none, none, some w26346, none, none, none, some w124, some w1348,
  none, none, none, some w158, some w1120, some w1789, some w5260, none, some w123, some w93, none, none,
  none, none, some w563, some w5537, some w1322, some w10233, some w684, some w1276, none, none, none, none,
  none, some w752, some w5548, some w7373, some w28671, some w11626, none, none, none, none, none, none,
  some w862, some w5834, some w13103, some w7997, none, none, none, none, none, none, none, some w7923,
  some w6495, none, none, none, none, none, none, none, none, none, some w9347, some w6508,
  none, none, none, none, none, none, none, none, none, some w10308, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9099, none, some w1385, none, none,
  none, some w8463, none, none, none, none, none, some w5211, none, none, none, some w14736,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14735
]
private def group8_pathWords30 : PathTable 10 := ⟨#[
  0, 0, 217592587585, 298089816625, 0, 434991899185, 0, 591131928385, 0,
  0, 0, 0, 211617810850, 280068852130, 0, 434618468770, 0, 0,
  0, 728121033010, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  591129769555, 0, 728121032995, 0, 0, 0, 0, 371390554900, 444690731860,
  0, 591129695860, 0, 728121029140, 0, 0, 0, 0, 0,
  444690739525, 0, 591131658085, 0, 0, 0, 0, 0, 0,
  0, 0, 517982065750, 591129695350, 0, 728118666070, 0, 0, 0,
  0, 0, 0, 0, 591131657575, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662013499000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696611334025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434149169, 14302091809, 18630613537, 22675038769, 27186993697, 32373880129, 0,
  41376114497, 45507433249, 0, 0, 0, 0, 22301608354, 0, 0,
  0, 40926265650, 45507433234, 0, 0, 0, 18630613539, 22675038739, 27186993699,
  32373871699, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793171220, 32373871444, 36945745524, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27793170741, 32373879109, 36945610597, 41375844197, 45507416629, 0, 0, 0,
  0, 0, 0, 32373871446, 36945728598, 40923898710, 45507416918, 0, 0,
  0, 0, 0, 0, 0, 36945605959, 41375843687, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881464, 43538208376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506812809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1200202259, 0,
  1737073171, 0, 0, 0, 2844213539, 0, 0, 0, 0,
  0, 1737073172, 0, 0, 0, 2719176308, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2719175798
]⟩

private def group8_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17764120281871, group8_pathWords30, 3, [2, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 44
  validPaths := (show group8_pathWords30.checked 17764120281871 = true from checked_of_cells (cells := group8_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w1189, some w614, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, some w25,
  none, some w322, none, none, none, some w0, none, none, none, none, some w7, some w490,
  none, some w7000, none, some w67, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w6999, none, some w700,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w7842, some w209, none, some w2251, none, none,
  none, some w1335, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w158, none, some w1789, none, none, none, some w92, none, none,
  none, none, none, some w22, none, none, none, some w365, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2551, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w7762, some w2110,
  none, some w149, none, none, none, some w6869, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9099, none, some w1385, none, none,
  none, some w6085, none, none, none, none, none, some w472, none, none, none, some w14736,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14735
]
private def group8_pathWords31 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 591150871585, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690731860,
  0, 591129695860, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591129695350, 0, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 14302091809, 18630613537, 0, 27186993697, 0, 0,
  0, 45507433249, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 18630613539, 0, 27186993699,
  0, 0, 0, 45507564579, 0, 0, 0, 0, 0,
  27793174820, 0, 0, 0, 45507564324, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507421014, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983069729, 1200202529, 0, 1737073441, 0,
  0, 0, 2740352033, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1200202259, 0,
  1737073171, 0, 0, 0, 2844213779, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2719176308, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2719175798
]⟩

private def group8_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998188823, group8_pathWords31, 2, [0, 2, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group8_pathWords31.checked 18038998188823 = true from checked_of_cells (cells := group8_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w84, none, none, some w110, some w13, none, none,
  none, some w2, none, some w83, none, none, none, some w12, none, none, none, some w25,
  none, some w322, none, none, none, none, none, none, none, none, some w77, some w490,
  none, some w7000, none, none, none, none, none, none, none, some w66, none, some w967,
  none, none, none, none, none, none, none, none, some w74, some w6999, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w9198, some w7842, some w209, some w202, some w2251, none, some w526,
  some w80, some w1335, none, none, some w183, some w51, some w203, some w692, none, none, some w85, some w1348,
  none, none, none, some w158, some w1120, some w1789, none, none, none, none, none, none,
  none, none, some w264, some w168, some w1322, some w10233, some w10284, none, none, none, none, none,
  none, some w752, some w169, some w3282, some w2299, none, none, none, none, none, none, none,
  some w862, some w174, some w13120, none, none, none, none, none, none, none, none, some w7923,
  some w167, none, none, none, none, none, none, none, none, none, some w9347, some w161,
  none, none, none, none, none, none, none, none, none, some w10308, none, none,
  none, none, none, none, none, none, none, none, none, some w6834, none, some w2110,
  none, some w149, none, none, none, none, none, none, none, some w3375, none, some w312,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1841
]
private def group8_pathWords32 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434991899425, 0, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  0, 591129695860, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 591129692005, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129695350, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434149169, 14302091809, 18630613537, 22675039009, 27186993697, 0, 36344969761,
  40926266145, 45507433249, 0, 0, 14049315234, 18630613554, 22675038994, 27186993714, 0,
  0, 40926266130, 45507433234, 0, 0, 0, 18630613539, 22675038739, 27186993699,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373871444, 36945745524, 41373881972, 0, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 36945741669, 41373878117, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 41373881462, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605959, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881464, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506812809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714634289, 0, 1200202529, 0, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 1200202514, 0, 1737073426,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073204
]⟩

private def group8_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998188839, group8_pathWords32, 3, [0, 1, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group8_pathWords32.checked 18038998188839 = true from checked_of_cells (cells := group8_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w4394, some w84, some w4199, none, some w110, some w13, none, none,
  some w8662, some w2, some w4396, some w83, some w3562, none, some w31919, some w12, none, none, none, some w25,
  some w30371, some w322, some w3872, none, some w31918, some w15778, none, none, none, none, some w77, none,
  some w401, none, none, none, none, none, none, none, none, some w66, none, some w5620,
  some w4652, some w3332, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w5083, none, none, none, none,
  none, none, none, none, none, none, some w5357, none, none, none, none, none,
  none, none, none, none, none, some w5368, none, none, none, none, none, none,
  none, none, none, none, none, some w18024, some w12777, none, some w202, none, none, none,
  none, none, none, none, some w183, none, some w203, none, none, none, none, none,
  none, none, none, none, some w1120, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6834, some w11042, none,
  some w9981, none, none, none, none, none, none, none, some w2202, none, some w2380, none,
  none, none, none, none, none, none, none, none, some w17304
]
private def group8_pathWords33 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361627223905, 434991899425, 517982078305, 0, 654820260385,
  728121033505, 0, 0, 251665864210, 298089816850, 361760323090, 434991899410, 517983196690, 0,
  654786827170, 728121033490, 0, 0, 0, 298089816595, 369680287555, 434991899155, 517981955395,
  0, 654786826915, 728118944035, 0, 0, 0, 0, 371390554420, 0,
  517983049300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 591147394885, 654815961925, 728120763205, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147394375, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265287800, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700639954825,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434149217, 15729116513, 0, 22675039009, 0, 0, 0,
  0, 0, 0, 0, 14049315234, 0, 22675038994, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 22675038739, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714634289, 880319009, 0, 1450457633, 0, 0,
  0, 0, 0, 0, 0, 983070226, 0, 1417189938, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1417189923
]⟩

private def group8_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998189607, group8_pathWords33, 2, [0, 1, 2, 4]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group8_pathWords33.checked 18038998189607 = true from checked_of_cells (cells := group8_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w883, some w3177, some w3, some w30376, some w84, some w2691, none, some w7484, some w208, none, none,
  some w26, some w2, some w4836, some w83, some w422, none, some w228, some w207, none, none, none, some w25,
  some w3077, some w322, some w2614, none, some w227, some w56, none, none, none, none, some w27, none,
  some w265, none, none, none, none, none, none, none, none, some w31, none, some w1059,
  some w2700, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w798, none, none, none, none,
  none, none, none, none, none, none, some w1511, none, none, none, none, none,
  none, none, none, none, none, some w1779, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, none, some w202, none, none, none,
  none, none, none, none, some w8470, none, some w203, none, none, none, none, none,
  none, none, none, none, some w1120, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w5479, some w9958, none,
  some w17301, none, none, none, none, none, none, none, some w4532, none, some w2380, none,
  none, none, none, none, none, none, none, none, some w17304
]
private def group8_pathWords34 : PathTable 10 := ⟨#[
  0, 182946387505, 233345423905, 298089816865, 370217158465, 434991899425, 517982086465, 0, 654786837025,
  728118944545, 0, 0, 251665994770, 298089816850, 370350257170, 434991899410, 517983327250, 0,
  654820250530, 728118944530, 0, 0, 0, 298089816595, 361090352995, 434991899155, 517981947235,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517981943380, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591129700165, 654818550085, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129699655, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982172280, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696110106505,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 0, 22675039009, 0, 0, 0,
  0, 0, 0, 0, 14584088994, 0, 22675038994, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 22675038739, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714634801, 913873441, 0, 1417034273, 0, 0,
  0, 0, 0, 0, 0, 983069714, 0, 1417189938, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1417189923
]⟩

private def group8_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998192655, group8_pathWords34, 2, [0, 1, 2, 4]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group8_pathWords34.checked 18038998192655 = true from checked_of_cells (cells := group8_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w1362, some w84, none, none, some w110, some w13, none, none,
  none, some w2, some w1361, some w83, none, none, none, some w12, none, none, none, some w25,
  some w6536, some w322, none, none, none, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, some w1405, some w967,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2071, some w2439, some w340, some w202, some w2387, none, some w526,
  some w80, some w1275, none, none, some w183, some w359, some w203, some w2386, none, none, some w85, some w1349,
  none, none, none, some w1463, some w1120, some w11313, none, none, none, none, none, none,
  none, none, some w264, some w168, none, none, none, none, none, none, none, none,
  none, some w308, some w169, some w4161, some w2299, none, none, none, none, none, none, none,
  some w1847, some w174, none, none, none, none, none, none, none, none, none, some w1979,
  some w167, none, none, none, none, none, none, none, none, none, some w2171, some w161,
  none, none, none, none, none, none, none, none, none, some w2396, none, none,
  none, none, none, none, none, none, none, none, none, some w6834, none, none,
  some w9981, some w149, none, none, none, none, none, none, none, none, some w2380, some w312,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1614
]
private def group8_pathWords35 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 370567389985, 434991899425, 0, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 370567389970, 434991899410, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 370567389715, 434991899155, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 591129692005, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157105, 14067210785, 18916942625, 22675039009, 26970006305, 0, 36344969761,
  40926266145, 45507560225, 0, 0, 14049315234, 18916942610, 22675038994, 26970006290, 0,
  0, 40926266130, 45507560210, 0, 0, 0, 18916942355, 22675038739, 26970006035,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945605733, 41373878117, 0, 0, 0, 0,
  0, 0, 0, 32373871430, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605735, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877880, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506755465, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714634289, 0, 0, 1450457633, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 0, 1417189938, 1737073426,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073477
]⟩

private def group8_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998196775, group8_pathWords35, 3, [0, 1, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group8_pathWords35.checked 18038998196775 = true from checked_of_cells (cells := group8_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w84, none, some w2697, some w110, some w13, none, none,
  none, some w2, none, some w83, none, some w1880, none, some w12, none, none, none, some w25,
  none, some w322, none, some w2512, none, none, none, none, none, none, some w77, none,
  none, some w311, none, none, none, none, none, none, none, some w66, none, some w967,
  none, none, none, none, none, none, none, none, some w74, some w3001, some w3567, some w2406,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w202, some w2251, none, some w526,
  some w80, some w449, none, none, some w183, some w51, some w203, some w692, none, none, some w85, some w204,
  none, none, none, some w158, some w1120, some w1789, none, none, some w4812, none, none, none,
  none, none, some w264, some w168, none, some w2296, some w928, none, none, none, none, none,
  none, some w308, some w169, some w4164, some w13099, some w3691, none, none, none, none, none, none,
  some w336, some w174, some w3164, some w3176, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w250, some w6409, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6402, some w1670, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4318
]
private def group8_pathWords36 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434991899425, 0, 591131858545, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 591149754130,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  591129961795, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591147398740, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 591129692005, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591147398230, 654733620310, 728115590230, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 22675039009, 27186993697, 0, 36344969761,
  40926266145, 45507564593, 0, 0, 14049315234, 18630613554, 22675038994, 27186993714, 0,
  0, 40926266130, 45507564594, 0, 0, 0, 18630613539, 22675038739, 27186993699,
  0, 0, 41374147907, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36945622612, 41391584852, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36946712389, 40920851269, 45507224389, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40920822870, 45507228758, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2271560481, 2557753889, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2266117206, 2585867350, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585867384
]⟩

private def group8_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998221351, group8_pathWords36, 3, [0, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group8_pathWords36.checked 18038998221351 = true from checked_of_cells (cells := group8_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, some w84, none, some w2402, none, none, none, none,
  some w26, some w2, none, some w83, none, some w473, some w228, some w50, none, none, none, some w25,
  none, some w322, none, some w2560, some w227, some w56, none, none, none, none, some w27, none,
  none, some w426, none, none, none, none, none, none, none, some w31, none, some w694,
  none, none, none, none, none, none, none, none, some w34, some w3435, some w2461, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w202, some w2251, none, some w1902,
  some w4813, none, none, none, none, some w51, some w203, some w692, none, some w913, some w1091, some w88,
  none, none, none, some w158, some w1120, some w1789, none, some w881, some w123, some w93, none, none,
  none, none, some w563, some w82, none, some w1522, some w1226, none, none, none, none, none,
  none, some w675, some w86, some w5833, some w3676, some w739, none, none, none, none, none, none,
  some w725, some w90, some w761, some w1434, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3261, some w1165, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6070
]
private def group8_pathWords37 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 434991899425, 0, 591132058945, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434991899410, 0, 591152960530,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  591129761395, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591129704020, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591129703510, 654775030870, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 22675039009, 27186993697, 0, 36947060033,
  41376245057, 0, 0, 0, 0, 18630613554, 22675038994, 27186993714, 0,
  36344959906, 41397146642, 45507564562, 0, 0, 0, 18630613539, 22675038739, 27186993699,
  0, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 36945753684, 41373890132, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36945606469, 40923439429, 45507354949, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268206166, 2586973270, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586973304
]⟩

private def group8_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998319631, group8_pathWords37, 3, [5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group8_pathWords37.checked 18038998319631 = true from checked_of_cells (cells := group8_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w3865, some w30605, none, none, some w110, some w13, none, none,
  some w26, some w2, some w824, some w11668, none, none, some w228, some w12, none, none, none, some w25,
  some w3557, some w30603, none, none, some w227, some w56, none, none, none, none, some w27, some w782,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w1899, none, none, some w302, none, none,
  none, none, none, none, some w1477, none, none, some w303, none, none, none, none,
  none, none, none, none, none, some w1121, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14457, some w11048, none,
  none, some w149, none, none, none, none, none, none, some w23406, none, none, some w312,
  none, none, none, none, none, none, none, none, none, some w1385
]
private def group8_pathWords38 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390554945, 435815064385, 0, 0, 654820260385,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 435815068690, 0, 0,
  654820250530, 728121033490, 0, 0, 0, 298089816595, 371390554435, 435815063875, 0,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 14050433569, 0, 0, 27238441761, 0, 0,
  0, 0, 0, 0, 15729120274, 0, 0, 27238441746, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 27238441491,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714634561, 983070017, 0, 0, 1737073441, 0,
  0, 0, 0, 0, 0, 878152098, 0, 0, 1737073426,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1737073171
]⟩

private def group8_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998450735, group8_pathWords38, 2, [0, 1, 2, 5]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group8_pathWords38.checked 18038998450735 = true from checked_of_cells (cells := group8_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w2906, none, none, some w110, some w13, none, none,
  none, some w2, none, some w1491, none, none, none, some w12, none, none, none, some w25,
  none, some w2005, none, none, none, none, none, none, none, none, some w77, some w1162,
  none, none, some w2917, some w1781, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1245, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w1899, some w274, some w14, some w302, some w6126, some w526,
  some w80, some w973, none, none, some w436, some w273, some w15, some w303, some w4351, none, some w85, some w993,
  none, none, none, some w1052, some w111, some w1121, some w5820, none, some w7945, some w1251, none, none,
  none, none, some w1599, some w168, some w895, some w9288, some w3545, some w3550, none, none, none, none,
  none, some w400, some w169, none, none, none, none, none, none, none, none, none,
  some w479, some w174, some w2762, none, none, none, none, none, none, none, none, some w1521,
  some w167, none, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1822, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4305,
  none, none, none, none, some w2738, some w11238, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w5220, some w25743,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w14760
]
private def group8_pathWords39 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690740305, 0, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 444690810130, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 444690732355, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 0, 654820059700, 728121020980, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 14050433569, 18648507169, 23211909921, 27238441761, 32373879889, 36344969761,
  40926266145, 45507494689, 0, 0, 15729124626, 18648507154, 23211909906, 27238441746, 32373949714,
  0, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  32373871939, 0, 40926253731, 45507563811, 0, 0, 0, 0, 23498203444,
  27793170740, 32373940564, 36344769076, 40926253620, 45507563828, 0, 0, 0, 0,
  0, 27793175061, 32373871429, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36945605718, 41373877622, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1165531681, 0, 0, 0,
  0, 2557821729, 2844218417, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557890868, 2844217652, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736871305
]⟩

private def group8_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998450791, group8_pathWords39, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group8_pathWords39.checked 18038998450791 = true from checked_of_cells (cells := group8_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, none, some w614, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w414, some w274, some w14, some w302, some w281, some w1375,
  some w2504, some w141, none, none, some w17, some w273, some w15, some w303, none, none, none, some w142,
  none, none, none, some w1052, some w111, some w1121, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, some w1322, none, some w162, some w1626, none, none, none, none,
  none, some w752, some w21, none, none, none, none, none, none, none, none, none,
  some w862, some w23, some w1250, none, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17220, some w4305,
  none, none, none, none, none, some w2114, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7252, none, none, none, none,
  none, some w8465, none, none, none, none, none, none, none, none, none, some w3819
]
private def group8_pathWords40 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 0, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 15729120289, 18648507169, 23211909921, 27238441761, 32373953569, 36344965681,
  40926263841, 45507564321, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  0, 0, 45507564306, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 32373871444, 0, 40926261540, 45507490084, 0, 0, 0, 0,
  0, 27793170741, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36946650198, 41390589302, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 897096225, 1165531681, 0, 0, 0,
  0, 0, 2844218145, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1165531683, 0,
  0, 0, 0, 0, 2844218403, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844218148
]⟩

private def group8_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998450967, group8_pathWords40, 3, [0, 2, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group8_pathWords40.checked 18038998450967 = true from checked_of_cells (cells := group8_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, some w730, some w13315, none, none, some w228, some w50, none, none, none, some w25,
  some w1589, some w30499, none, none, some w227, some w56, none, none, none, none, some w27, some w782,
  some w401, some w13384, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1477, some w273, some w15, some w303, none, none, none, none,
  none, none, none, some w1052, some w111, some w1121, none, none, none, none, none, none,
  none, none, some w1582, some w82, none, none, none, none, none, none, none, none,
  none, some w675, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2202, some w2242, some w7778, some w312,
  none, none, none, none, none, none, none, some w7252, some w23764, some w1385, none, none,
  none, none, none, none, none, none, some w23765, some w5211, none, none, none, none,
  none, none, none, none, none, some w23792
]
private def group8_pathWords41 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 417777359410, 0, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361154255395, 417777359395, 0,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  517983049300, 591147394900, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15729120274, 18648507154, 23211909906, 27238441746, 0,
  0, 0, 0, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  0, 0, 0, 0, 0, 0, 0, 0, 23498207764,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793170757, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070226, 1165531698, 1468637970, 1737073426,
  0, 0, 0, 0, 0, 0, 0, 1165531683, 1468637715,
  1737073171, 0, 0, 0, 0, 0, 0, 0, 0,
  1468637716, 1737073172, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1630181493
]⟩

private def group8_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998451727, group8_pathWords41, 2, [1, 2, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group8_pathWords41.checked 18038998451727 = true from checked_of_cells (cells := group8_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w4394, none, some w4199, some w31608, none, some w13, none, none,
  none, some w30201, some w15524, some w30497, none, none, none, some w12, none, none, none, some w25,
  none, some w30495, some w3872, some w31595, none, none, none, none, none, none, some w77, some w1162,
  some w15604, some w31602, none, some w33006, none, none, none, none, none, some w66, none, none,
  none, some w3332, none, none, none, none, none, none, some w74, some w1245, none, some w33005,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w1899, some w209, some w1282, some w9228, none, some w18714,
  some w80, some w973, none, none, some w25916, some w26140, none, none, none, none, some w85, some w993,
  none, none, none, some w1052, some w111, some w1121, none, some w7374, some w28663, some w30058, none, none,
  none, none, some w1599, some w168, some w2890, some w18713, some w28592, some w30061, none, none, none, none,
  none, some w308, some w169, some w28033, some w4806, some w5052, none, none, none, none, none, none,
  some w336, some w174, some w28591, some w30057, none, none, none, none, none, none, none, some w1521,
  some w167, none, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1822, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1841, none, none, none, some w11239,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w11174
]
private def group8_pathWords42 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 361627223905, 0, 517982078305, 591131858785, 0,
  728121033505, 0, 0, 0, 288137644450, 361606121890, 417489979810, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 417326462275, 517981955395,
  591129900355, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  517982066260, 591131666260, 0, 728120037940, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 728120763205, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 0, 728119915030, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 14050433569, 18630613537, 23211909681, 27238441521, 0, 36945741153,
  40926266145, 45507494689, 0, 0, 13259737506, 18008738210, 0, 0, 0,
  0, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  0, 36945618243, 41374086467, 45507502371, 0, 0, 0, 0, 23498203444,
  27793170740, 32373872212, 36945729108, 40925270580, 45507502388, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945729141, 40925995845, 45507547973, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40925147670, 45507494678, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073204, 0, 0, 0, 2844221748, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2719171958
]⟩

private def group8_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17764120544807, group8_pathWords42, 3, [3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group8_pathWords42.checked 17764120544807 = true from checked_of_cells (cells := group8_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells43 : List (Option (WordWitness 10)) := [
  none, none, some w166, some w697, none, some w30512, some w2691, some w31614, none, none, none, none,
  some w5600, some w30188, some w4016, some w30510, none, none, none, some w50, none, none, none, some w25,
  some w3077, none, some w2614, some w31589, none, some w56, none, none, none, none, some w5058, some w30604,
  some w265, some w7469, none, some w10481, none, none, none, none, none, some w4841, none, none,
  none, some w374, none, none, none, none, none, none, some w4853, some w31598, none, some w11786,
  none, none, none, none, none, none, none, some w4856, none, none, none, none,
  none, none, none, none, none, none, some w5352, none, none, none, none, none,
  none, none, none, none, none, some w5629, none, none, none, none, none, none,
  none, none, none, none, none, some w18025, some w25978, some w209, some w1282, some w9228, none, some w4162,
  some w28679, some w4185, none, none, some w25907, some w18075, none, none, none, none, some w124, some w4627,
  none, none, none, some w1052, some w111, some w1121, none, some w3994, some w123, some w93, none, none,
  none, none, some w563, some w26765, some w1374, some w1143, some w15296, some w546, none, none, none, none,
  none, some w675, some w5548, some w8549, some w564, some w1274, none, none, none, none, none, none,
  some w725, some w5834, some w18884, some w13261, none, none, none, none, none, none, none, some w28031,
  some w6495, none, none, none, none, none, none, none, none, none, some w28670, some w6508,
  none, none, none, none, none, none, none, none, none, some w29050, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w5211, none, none, none, some w4762,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w24974
]
private def group8_pathWords43 : PathTable 10 := ⟨#[
  0, 0, 217592587585, 298089816625, 0, 425916396865, 517982086465, 591131997505, 0,
  0, 0, 0, 211617810850, 280084580770, 361102805410, 425543043490, 0, 0,
  0, 728121033010, 0, 0, 0, 298089816595, 361090352995, 0, 517981947235,
  591129761635, 0, 728121032995, 0, 0, 0, 0, 371390554900, 435815064340,
  517981943380, 591129700180, 0, 728120046100, 0, 0, 0, 0, 0,
  444690739525, 0, 0, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517982065750, 591131657590, 0, 728119906870, 0, 0, 0,
  0, 0, 0, 0, 591131657575, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662013499000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696611334025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153521, 14587304481, 18630613537, 23211909681, 27238441521, 0, 36945749313,
  41376183617, 45507502881, 0, 0, 13226183074, 17505421730, 0, 0, 0,
  0, 40926265650, 45507502866, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  0, 36945610083, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27238441492, 32373880404, 36945606228, 40925278740, 45507555860, 0, 0, 0, 0,
  0, 27793170757, 32373879109, 36945606261, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32373871702, 36945728598, 40925139510, 45507494198, 0, 0,
  0, 0, 0, 0, 0, 36945728599, 41375843687, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41375843704, 43538208376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43538208649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073172, 0, 0, 0, 2844222228, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2721138038
]⟩

private def group8_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17764120547855, group8_pathWords43, 3, [3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group8_pathWords43.checked 17764120547855 = true from checked_of_cells (cells := group8_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w974, some w5606, some w59, some w4650, some w614, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  some w265, some w7469, none, some w4663, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, some w185, none, some w4442,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w18025, some w414, some w274, some w14, some w302, none, some w188,
  some w6948, some w4185, none, none, some w17, some w273, some w15, some w303, some w254, some w6934, none, some w4627,
  none, none, none, some w1052, some w111, some w1121, some w2674, some w28045, some w16, some w333, none, none,
  none, none, some w432, some w22, some w1374, some w1143, some w6148, some w165, none, none, none, none,
  none, some w87, some w21, some w8549, some w160, some w475, none, none, none, none, none, none,
  some w96, some w23, some w5565, some w5301, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w23541,
  none, some w149, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w1051,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3960
]
private def group8_pathWords44 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361491887665, 428045980705, 517983327265, 591151977505, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  517981943380, 591129700180, 0, 728120045860, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728119910710, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153521, 15729120289, 18648507169, 23211909921, 27238441761, 0, 36946990113,
  41396163617, 45507502881, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 32373957954,
  36946998594, 0, 45507502866, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  32373884259, 36945811299, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 32373880404, 36945606228, 40925278500, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36945606261, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40925143350, 45507494454, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1165376033, 0, 1737073441, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2735883638
]⟩

private def group8_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998454807, group8_pathWords44, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 49
  validPaths := (show group8_pathWords44.checked 18038998454807 = true from checked_of_cells (cells := group8_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w10377, some w704, some w8670, none, none, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w1162,
  some w265, some w7469, none, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1245, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w1899, some w3821, some w1282, some w9228, none, none,
  some w80, some w973, none, none, some w183, some w14906, some w4329, some w11310, none, none, some w85, some w993,
  none, none, none, some w1052, some w111, some w1121, none, none, none, none, none, none,
  none, none, some w1599, some w168, some w1374, some w1143, some w11499, none, none, none, none, none,
  none, some w308, some w169, some w8549, none, none, none, none, none, none, none, none,
  some w336, some w174, some w2762, none, none, none, none, none, none, none, none, some w1521,
  some w167, none, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1822, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4305,
  some w1786, some w9110, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w7257, some w1841, none, none, none, none,
  none, none, none, none, none, some w12510
]
private def group8_pathWords45 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 289465211425, 361691126305, 426367293985, 0, 0, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  517981943380, 591129700180, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 14050433569, 18093742625, 23211909681, 27238441521, 0, 0,
  40926266145, 45507494689, 0, 0, 14049315234, 18091575714, 22605695394, 26647955874, 0,
  0, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  0, 0, 0, 0, 0, 0, 0, 0, 23498203444,
  27793170740, 32373880404, 36945606228, 41373886292, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945606261, 0, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373877622, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1165531681, 1450744353, 1702402593, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1468637748, 1737073204, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1663735925
]⟩

private def group8_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17764120547879, group8_pathWords45, 3, [0, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group8_pathWords45.checked 17764120547879 = true from checked_of_cells (cells := group8_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w3182, none, some w2697, some w110, some w13, none, none,
  none, some w2, none, some w1982, none, some w1880, none, some w12, none, none, none, some w25,
  none, none, none, some w2512, none, none, none, none, none, none, some w77, some w1162,
  none, some w311, none, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1245, some w3567, some w2406,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, none, some w274, none, some w302, none, some w526,
  none, none, none, none, none, some w273, none, some w303, none, some w28096, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w168, none, some w2296, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w174, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12446, none, some w4305,
  none, some w149, none, some w250, none, none, none, none, none, some w9092, none, some w312,
  none, some w1021, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1841, none, some w14661, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6402
]
private def group8_pathWords46 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434918561905, 0, 591131858545, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 434926880530, 0, 591149754130,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  591129961795, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 591147398740, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 654733620310, 728115590230, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 0, 18648507169, 0, 27238441761, 0, 36344969761,
  0, 0, 0, 0, 0, 18648507154, 0, 27238441746, 0,
  36946859794, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793170740, 0, 36945622612, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 708073073, 0, 1165531681, 0, 1737073441, 0,
  2271560481, 0, 0, 0, 0, 0, 1135183634, 0, 1737073426,
  0, 2271560466, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073204, 0, 2309101396, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2266117206
]⟩

private def group8_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998483495, group8_pathWords46, 2, [0, 1, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group8_pathWords46.checked 18038998483495 = true from checked_of_cells (cells := group8_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, some w2402, none, none, none, none,
  some w26, some w2, none, some w3867, none, some w473, some w228, some w50, none, none, none, some w25,
  none, some w2996, none, some w2560, some w227, some w56, none, none, none, none, some w27, some w782,
  none, some w426, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, some w2461, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w274, some w14, some w302, none, some w1902,
  some w4813, none, none, none, some w1477, some w273, some w15, some w303, none, some w13043, some w1091, some w88,
  none, none, none, some w1052, some w111, some w1121, none, some w28026, some w123, some w93, none, none,
  none, none, some w1582, some w82, none, some w1522, some w1226, none, none, none, none, none,
  none, some w675, some w86, some w1218, some w3676, some w739, none, none, none, none, none, none,
  some w725, some w90, some w761, some w1434, none, none, none, none, none, none, none, some w1552,
  some w113, none, none, none, none, none, none, none, none, none, some w1745, some w114,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3261, some w1165, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w12625
]
private def group8_pathWords47 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 591132058945, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434885855650, 0, 591152960530,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 434885007475, 0,
  591129761395, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 591129704020, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 654775030870, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18648507169, 23211909921, 27238441761, 0, 36947060033,
  41376245057, 0, 0, 0, 15729120274, 18648507154, 23211909906, 27238441746, 0,
  36947055634, 41397146642, 45507564562, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  0, 36945610099, 40926265635, 45507564563, 0, 0, 0, 0, 23498207764,
  27793175060, 0, 36945753684, 41373890132, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36945606501, 40923439429, 45507354949, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268206166, 2586973270, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585871736
]⟩

private def group8_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998581775, group8_pathWords47, 3, [5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group8_pathWords47.checked 18038998581775 = true from checked_of_cells (cells := group8_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1981, none, some w107, some w614, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w426, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, none, some w2212,
  some w418, some w41, none, none, some w17, some w273, some w15, some w303, none, some w246, none, none,
  none, none, none, some w1052, some w111, some w1121, none, some w2149, some w16, some w333, none, none,
  none, none, some w432, some w22, none, some w1522, some w1226, none, none, none, none, none,
  none, some w87, some w21, some w1218, none, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2140,
  none, some w149, none, some w751, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, some w6063, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372
]
private def group8_pathWords48 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434910103345, 0, 591152960545, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591129704020, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 0, 36947055649,
  41397146657, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  36947060034, 0, 0, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  0, 36945811059, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 36945753684, 41373890132, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36945606501, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164392993, 0, 1737073441, 0,
  2271560241, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 2309191252, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726
]⟩

private def group8_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998581783, group8_pathWords48, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group8_pathWords48.checked 18038998581783 = true from checked_of_cells (cells := group8_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, some w84, none, none, none, none, none, none,
  some w26, some w2, none, some w83, none, none, some w228, some w50, none, none, none, some w25,
  none, some w322, none, none, some w227, some w56, none, none, none, none, some w27, some w782,
  none, none, none, none, none, none, none, none, none, some w31, none, some w694,
  none, none, none, none, none, none, none, none, some w34, some w7472, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w274, none, some w302, none, none,
  none, none, none, none, some w1477, some w273, none, some w303, none, none, none, none,
  none, none, none, some w1052, none, some w1121, none, none, none, none, none, none,
  none, none, none, some w82, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14457, some w11048, some w2110,
  none, some w149, none, none, none, none, none, none, some w4532, some w3375, none, some w312,
  none, none, none, none, none, none, none, some w9099, none, some w1385, none, none,
  none, none, none, none, none, none, none, some w5211
]
private def group8_pathWords49 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 434991899425, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434991899410, 0, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386710, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18648507169, 0, 27238441761, 0, 0,
  0, 0, 0, 0, 15729120274, 18648507154, 0, 27238441746, 0,
  0, 0, 0, 0, 0, 0, 18648506899, 0, 27238441491,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714634561, 983070017, 1200202529, 0, 1737073441, 0,
  0, 0, 0, 0, 0, 983069714, 1200202514, 0, 1737073426,
  0, 0, 0, 0, 0, 0, 0, 1200202259, 0,
  1737073171, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073172
]⟩

private def group8_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998712847, group8_pathWords49, 2, [0, 1, 2, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group8_pathWords49.checked 18038998712847 = true from checked_of_cells (cells := group8_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, some w4636, none, none, none, none, none, none,
  some w26, some w2, none, some w477, some w1111, none, some w228, some w50, none, none, none, some w25,
  none, some w4635, some w1556, none, some w227, some w56, none, none, none, none, some w27, some w490,
  some w11686, none, some w4424, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w15682, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w209, some w14, some w2252, some w5549, none,
  some w2504, some w141, none, none, none, some w51, some w15, some w1618, some w851, some w913, some w11526, some w142,
  none, none, none, some w158, some w111, some w2287, some w5260, some w881, some w123, some w93, none, none,
  none, none, some w563, some w82, some w11356, some w5265, some w684, some w1276, none, none, none, none,
  none, some w752, some w86, none, some w1057, none, none, none, none, none, none, none,
  some w862, some w90, some w15337, some w15372, none, none, none, none, none, none, none, some w1053,
  some w13087, some w11608, none, none, none, none, none, none, none, none, some w1129, some w114,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w5211, none, none, some w6068, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w17639
]
private def group8_pathWords50 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 444690740545, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690813970, 508217039410, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 444690732115, 508217039395,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444690731860,
  508201441300, 0, 654820221460, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662017677430, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630613537, 23211909921, 27793175873, 32373880129, 0,
  40926263841, 45507564321, 0, 0, 0, 18630613554, 23211909906, 27180702258, 32373953554,
  36344959906, 41395058706, 45507564306, 0, 0, 0, 18630613539, 23211909651, 27180702243,
  32373871699, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 31763109908, 36344930836, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27793170741, 32373940549, 0, 41391589221, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36946711638, 41394903158, 43542386806, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 40821732711, 45501003111, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073172, 0, 0, 2557891348, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2551358294
]⟩

private def group8_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039000023823, group8_pathWords50, 3, [3, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group8_pathWords50.checked 18039000023823 = true from checked_of_cells (cells := group8_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, some w2691, none, none, none, none, none,
  some w26, some w2, some w4016, none, some w422, none, some w228, some w50, none, none, none, some w25,
  some w3077, none, some w1556, none, some w227, some w56, none, none, none, none, some w27, none,
  some w265, none, some w598, none, none, none, none, none, none, some w31, some w30876, none,
  some w2700, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w32027, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, some w1503, some w4162,
  none, none, none, none, some w25975, some w11266, some w15, some w1618, some w27288, some w607, some w124, some w88,
  none, none, none, some w158, some w111, some w2287, some w4781, some w3994, some w123, some w93, none, none,
  none, none, some w563, some w82, some w27167, some w1143, some w4369, some w546, none, none, none, none,
  none, some w675, some w86, some w4354, some w564, some w1274, none, none, none, none, none, none,
  some w725, some w90, none, none, none, none, none, none, none, none, none, some w781,
  some w113, some w29071, none, none, none, none, none, none, none, none, some w28677, some w114,
  none, none, none, none, none, none, none, none, none, some w29072, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w17293, none, some w5771, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w8401
]
private def group8_pathWords51 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 517982086465, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361102805410, 0, 517983327250, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361090352995, 0, 508217039395,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517981943380, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444690800965, 507656110405, 0, 654818550085, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662018802055, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 32373957953, 36945749313,
  0, 0, 0, 0, 14583695778, 18626549778, 23211909906, 27180702258, 32233579426,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27180702243,
  31763564963, 36945610083, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 31728506900, 36945606228, 40926159380, 45507555860, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36343259461, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43543511431, 0,
  0, 0, 0, 0, 0, 0, 0, 41376175128, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43543511433, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1410898467,
  0, 1985221283, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1983521093
]⟩

private def group8_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039000027663, group8_pathWords51, 3, [2, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group8_pathWords51.checked 18039000027663 = true from checked_of_cells (cells := group8_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, some w137, none, none, none, none, none, none, none,
  some w26, some w2, some w136, none, some w1111, none, some w228, some w50, none, none, none, some w25,
  some w744, none, some w1556, none, some w227, some w56, none, none, none, none, some w27, none,
  none, none, some w598, none, none, none, none, none, none, some w31, some w833, none,
  some w5910, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w340, some w14, none, none, none,
  none, none, none, none, some w1478, some w359, some w15, some w1618, some w10167, some w913, some w124, some w88,
  none, none, none, some w1463, some w111, some w2287, some w10166, some w881, some w123, some w93, none, none,
  none, none, some w563, some w82, none, none, some w2449, some w1009, none, none, none, none,
  none, some w675, some w86, some w2339, some w8580, some w6173, none, none, none, none, none, none,
  some w1420, some w90, none, none, none, none, none, none, none, none, none, some w1645,
  some w113, none, none, none, none, none, none, none, none, none, some w1768, some w114,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w12483, none, none, none,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w7280
]
private def group8_pathWords52 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 362514326305, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 0, 508217039410, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 362514326035, 0, 508217039395,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 0, 662265427525, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18916942625, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 15729124370, 18916942610, 23211909906, 27180702258, 31744105010,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 18916942355, 23211909651, 27180702243,
  31744104995, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 0, 41374217812, 43790136916, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36946711653, 41374217797, 43790136901, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572600, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1416069411,
  0, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2586973285
]⟩

private def group8_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039000031759, group8_pathWords52, 3, [2, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group8_pathWords52.checked 18039000031759 = true from checked_of_cells (cells := group8_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, some w2402, none, none, none, none,
  some w26, some w2, none, some w3867, some w1111, some w473, some w228, some w50, none, none, none, some w25,
  none, some w2996, some w1556, some w2560, some w227, some w56, none, none, none, none, some w27, none,
  none, some w426, some w31829, some w11776, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w2461, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w10447, none, none, none, none, none,
  none, none, none, none, none, some w10461, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, some w1902,
  some w4813, none, none, none, none, some w51, some w15, some w1618, some w9252, some w913, some w1091, some w88,
  none, none, none, some w158, some w111, some w2287, some w4781, some w881, some w123, some w93, none, none,
  none, none, some w563, some w82, none, some w1522, some w1226, some w15477, none, none, none, none,
  none, some w675, some w86, some w1218, some w3676, some w739, none, none, none, none, none, none,
  some w725, some w90, some w761, some w1434, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w13140, some w10312,
  none, none, none, none, none, none, none, none, none, some w13189, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3950, none, none, none, some w1295,
  none, none, none, none, none, none, none, none, none, some w24198
]
private def group8_pathWords53 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 591132058945, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434885855650, 508217039410, 591152960530,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 434885007475, 508217039395,
  591129761395, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591129704020, 653147731540, 728016057940, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654775030870, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662019920920, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696714084745,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 36947060033,
  41376245057, 0, 0, 0, 0, 18630613554, 23211909906, 27180702258, 31763564962,
  36344959906, 41397146642, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27180702243,
  31763564963, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 36945753684, 41373890132, 45501085268, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36945606501, 40923439429, 45507354949, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146648, 43544630296,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879055753, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164411171, 0,
  0, 0, 2271559971, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2166584916
]⟩

private def group8_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039000154639, group8_pathWords53, 3, [2, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group8_pathWords53.checked 18039000154639 = true from checked_of_cells (cells := group8_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, some w84, none, none, none, none, none, none,
  some w26, some w2, some w13298, some w83, some w1111, none, some w228, some w50, none, none, none, some w25,
  some w15532, some w322, some w1556, none, some w227, some w56, none, none, none, none, some w27, none,
  none, none, some w598, none, none, none, none, none, none, some w31, none, some w694,
  none, none, none, none, none, none, none, none, some w34, none, some w8729, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w202, some w2251, none, none,
  none, none, none, none, none, some w51, some w203, some w1618, some w9252, some w913, some w124, some w88,
  none, none, none, some w158, some w1120, some w2287, some w4781, some w881, some w123, some w93, none, none,
  none, none, some w563, some w82, none, none, some w2449, some w1009, none, none, none, none,
  none, some w675, some w86, some w7373, some w10292, none, none, none, none, none, none, none,
  some w725, some w90, some w18931, some w11572, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1385, none, none,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165
]
private def group8_pathWords54 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 434991899425, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 371314956850, 434991899410, 508217039410, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 371314956835, 434991899155, 508217039395,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265427030, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 22675039009, 27186993697, 0, 0,
  0, 0, 0, 0, 0, 18630613554, 22675038994, 27180702258, 31763564962,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 18630613539, 22675038739, 27180702243,
  31763564963, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 0, 41374217812, 43790136916, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36945610597, 41391589189, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 41374217302, 43790136406, 0, 0,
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

private def group8_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039000285711, group8_pathWords54, 3, [2, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group8_pathWords54.checked 18039000285711 = true from checked_of_cells (cells := group8_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w10398, some w1111, none, some w228, some w50, none, none, none, some w25,
  none, some w11671, some w1556, none, some w227, some w56, none, none, none, none, some w27, some w782,
  none, none, some w598, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w274, some w14, some w302, none, none,
  none, none, none, none, some w1477, some w273, some w15, some w303, some w11346, some w913, some w124, some w88,
  none, none, none, some w1052, some w111, some w1121, some w12897, some w881, some w123, some w93, none, none,
  none, none, some w1582, some w82, none, none, some w2449, some w1009, none, none, none, none,
  none, some w675, some w86, none, some w1057, none, none, none, none, none, none, none,
  some w725, some w90, some w10293, none, none, none, none, none, none, none, none, some w1552,
  some w113, none, none, none, none, none, none, none, none, none, some w1745, some w114,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3950, none, none, none, none,
  some w611, none, none, none, none, none, none, none, none, none, some w17689
]
private def group8_pathWords55 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 443792529970, 508217039410, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 443792529955, 508217039395,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18648507169, 23211909921, 27238441761, 0, 0,
  0, 0, 0, 0, 15729120274, 18648507154, 23211909906, 27238441746, 31475669554,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  31475669539, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23498207764,
  27793175060, 0, 0, 41374217812, 43790136916, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 0, 41391589221, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 41391589206, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164411171, 0,
  0, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2585888596
]⟩

private def group8_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039000547855, group8_pathWords55, 3, [2, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group8_pathWords55.checked 18039000547855 = true from checked_of_cells (cells := group8_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w1363, none, some w38, some w11, none, none,
  some w26, some w2, some w285, none, some w5068, none, some w354, some w50, none, none, none, some w25,
  some w8010, none, some w4197, none, some w3319, some w0, none, none, none, none, some w27, none,
  none, none, some w215, none, none, none, none, none, none, some w31, none, none,
  some w32033, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w3437, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4982, some w130, none, none, none, none, none,
  some w79, some w283, none, none, some w17, none, none, none, none, none, some w124, some w771,
  none, none, none, none, none, none, none, none, some w16, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, some w1812, some w8378, none,
  none, none, none, none, some w193, some w11196, none, none, some w11045, none, none, none,
  none, none, some w398, some w6872, none, none, none, none, none, none, none, none,
  some w611, some w17753, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4757
]
private def group8_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 508218218545, 0, 662372242465,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 508216707490, 0,
  662372242450, 728121033010, 0, 0, 0, 298089816595, 371390555155, 0, 508216650115,
  0, 661983160195, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 661982312020, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662030223205, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 653810287975, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11333494081, 15729124673, 0, 0, 0, 0, 0,
  40926265905, 43896951841, 0, 0, 15729124674, 0, 0, 0, 0,
  0, 40926265650, 43896951826, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609646641, 947278881, 0, 0, 0, 0,
  0, 2557891617, 2743559489, 0, 0, 947278866, 0, 0, 0,
  0, 0, 2557891602, 2743559490, 0, 0, 0, 0, 0,
  0, 0, 0, 2557891603, 2722457475, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2722457481
]⟩

private def group8_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006315039, group8_pathWords56, 2, [0, 1, 2, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group8_pathWords56.checked 18039006315039 = true from checked_of_cells (cells := group8_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w3865, none, some w853, none, some w110, some w13, none, none,
  some w26, some w2, some w824, none, some w5068, none, some w354, some w12, none, none, none, some w25,
  some w3557, none, some w4197, none, some w3319, some w56, none, none, none, none, some w27, none,
  none, none, some w215, none, none, none, none, none, none, some w31, none, none,
  some w32005, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w3437, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w183, some w51, some w15, none, none, none, some w85, none,
  none, none, none, some w158, some w111, none, none, none, some w123, none, none, none,
  none, none, some w4140, none, none, none, some w1587, none, none, none, none, none,
  none, none, none, none, some w1160, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w11045, some w1498, some w23729, none,
  none, none, some w398, none, none, none, none, some w2063, some w2736, none, none, none,
  some w611, none, none, none, none, none, some w5485, none, none, none, some w3133, none,
  none, none, none, none, none, none, none, none, some w11147
]
private def group8_pathWords57 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390554945, 0, 508219136545, 0, 654820260385,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 0, 508216707490, 0,
  662372242450, 728121033490, 0, 0, 0, 298089816595, 371390554435, 0, 508216650115,
  0, 661983160195, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 661982312020, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 661983037285, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 653810287975, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 14049315234, 18630613554, 23211909906, 0, 0,
  0, 40926266130, 0, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 40926265635, 0, 0, 0, 0, 0, 23211516436,
  0, 0, 0, 41376314964, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 41373894501, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 947278866, 1164411666, 1450718226, 0,
  0, 0, 2557891602, 0, 0, 0, 0, 1164413347, 1450744355,
  0, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  1450717716, 0, 0, 0, 2587391572, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2553946437
]⟩

private def group8_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006315055, group8_pathWords57, 2, [1, 2, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group8_pathWords57.checked 18039006315055 = true from checked_of_cells (cells := group8_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, some w3722, none, none, none,
  some w26, some w2, none, none, some w5068, none, some w354, some w50, none, none, none, some w25,
  none, none, some w4197, none, some w3319, some w56, none, none, none, none, some w27, some w344,
  none, none, some w32031, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w3437, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w436, none, none, none, some w27188, none, some w2817, some w771,
  none, none, none, none, none, none, some w27187, none, some w123, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w15285, some w3175, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w11045, none, none, none,
  some w12537, none, some w398, some w6871, none, none, none, none, none, none, some w5771, none,
  some w611, some w2166, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w9148, some w14838, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w7812
]
private def group8_pathWords58 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 662021039425,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 508216707490, 0,
  662372242450, 728121033010, 0, 0, 0, 298089816595, 0, 0, 508216650115,
  0, 661983160195, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 0, 662021039380, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 653810287975, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15729124626, 0, 0, 0, 31760550306,
  0, 41398265106, 43896951826, 0, 0, 0, 0, 0, 0,
  31760492931, 0, 40926265635, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40863143271, 45503092071, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 947278866, 0, 0, 0,
  1985221538, 0, 2557891602, 2743559442, 0, 0, 0, 0, 0,
  0, 1985221283, 0, 2557891603, 2844222739, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553419111, 2843940199,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719311753
]⟩

private def group8_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006315087, group8_pathWords58, 2, [1, 2, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group8_pathWords58.checked 18039006315087 = true from checked_of_cells (cells := group8_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, some w1363, none, some w38, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w25,
  none, some w3078, none, none, none, some w0, none, none, none, none, some w7, some w344,
  some w30898, none, some w3884, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w32034, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w4764, some w1318, some w14, some w2747, some w1690, some w1375,
  some w79, some w283, none, none, some w436, some w51, some w15, none, some w1413, none, some w2817, some w1132,
  none, none, none, some w158, some w111, none, some w11380, none, some w16, some w1251, none, none,
  none, none, some w73, some w22, some w895, some w11410, some w1225, some w4178, none, none, none, none,
  none, some w400, some w21, none, some w1160, none, none, none, none, none, none, none,
  some w479, some w23, none, some w192, none, none, none, none, none, none, none, some w662,
  some w15285, some w3175, none, none, none, none, none, none, none, none, some w711, some w37,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w193, some w10093, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2431, some w7831,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25008
]
private def group8_pathWords59 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 508218218545, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 444690744595, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  508168804900, 0, 662372241700, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662034266230, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 13599536721, 18630588961, 23211909921, 27181881393, 32373941329, 36344965681,
  40926265905, 43896951841, 0, 0, 15729124626, 18630613554, 23211909906, 0, 32373937474,
  0, 41398265106, 45507563826, 0, 0, 0, 18630613539, 23211909651, 0,
  32373884179, 0, 40926265875, 45507563811, 0, 0, 0, 0, 23211909924,
  27793174820, 32373940564, 36344773156, 40926253860, 43896951076, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 0, 41373894501, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 40863143271, 45503092071, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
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
  0, 2722435977
]⟩

private def group8_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006315095, group8_pathWords59, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group8_pathWords59.checked 18039006315095 = true from checked_of_cells (cells := group8_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w2906, some w853, none, some w110, some w13, none, none,
  none, some w2, none, some w1491, none, none, none, some w12, none, none, none, some w25,
  none, some w2005, none, none, none, none, none, none, none, none, some w77, some w344,
  some w30896, none, some w32012, some w1781, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w32011, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w4764, some w1318, some w14, some w1761, some w6126, some w526,
  some w80, some w449, none, none, some w436, some w51, some w15, none, some w4351, none, some w85, some w1132,
  none, none, none, some w158, some w111, none, some w5820, none, some w28659, some w1251, none, none,
  none, none, some w264, some w168, some w895, some w9288, some w3545, some w3550, none, none, none, none,
  none, some w400, some w169, none, some w1160, none, none, none, none, none, none, none,
  some w479, some w174, none, some w29023, none, none, none, none, none, none, none, some w662,
  some w15285, some w3175, none, none, none, none, none, none, none, none, some w711, some w161,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w2163, some w24995, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w5220, some w7831,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w24958
]
private def group8_pathWords60 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690740305, 508219136545, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 444690810130, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 444690732355, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690800980,
  508167886900, 0, 661984278580, 728121020980, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661984131190, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 13599536721, 18630588961, 23211909921, 27182799393, 32373879889, 36344969761,
  40926266145, 45507564593, 0, 0, 15729124626, 18630613554, 23211909906, 0, 32373949714,
  0, 40926266130, 45507563826, 0, 0, 0, 18630613539, 23211909651, 0,
  32373871939, 0, 41374017411, 45507563811, 0, 0, 0, 0, 23211909684,
  27793170740, 32373940564, 36344769076, 40926253620, 45507563828, 0, 0, 0, 0,
  0, 27793175061, 32373871429, 0, 41373894501, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36945605718, 0, 43508840566, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 40863143271, 45503092071, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891633, 2721609297, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557890868, 2843943252, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719302537
]⟩

private def group8_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006315111, group8_pathWords60, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group8_pathWords60.checked 18039006315111 = true from checked_of_cells (cells := group8_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, some w529, none, none, some w3722, none, none, none,
  some w26, some w2, none, some w600, some w5068, none, some w354, some w50, none, none, none, some w25,
  none, some w8021, some w4197, none, some w3319, some w56, none, none, none, none, some w27, some w109,
  some w30900, none, some w2842, some w580, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w32038, none,
  none, none, none, none, none, none, none, some w39, some w3437, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w1318, some w14, some w26852, some w11353, none,
  some w1727, some w1037, none, none, none, some w51, some w15, some w6901, some w1270, some w913, some w124, some w771,
  none, none, none, some w158, some w111, some w4773, some w8518, some w881, some w123, some w176, none, none,
  none, none, some w4140, some w82, some w352, some w9290, some w1116, some w3294, none, none, none, none,
  none, some w146, some w86, none, some w1160, none, none, none, none, none, none, none,
  some w159, some w90, some w4365, some w679, none, none, none, none, none, none, none, some w200,
  some w657, some w1184, none, none, none, none, none, none, none, none, some w234, some w114,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1865, none, some w3515, none, none, none, none, none,
  none, none, none, none, some w7801
]
private def group8_pathWords61 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 444690801985, 0, 0, 662021039425,
  0, 0, 0, 251665994770, 298089816850, 0, 444690797650, 508216707490, 0,
  662372242450, 728121033010, 0, 0, 0, 298089816595, 0, 444690748435, 508216650115,
  0, 661983160195, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  508192981780, 0, 662372241940, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662049994870, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 653810287975, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630588961, 23211909921, 27786880321, 31762061361, 0,
  41398265121, 45507564081, 0, 0, 0, 18630613554, 23211909906, 27180370338, 32373937234,
  36344959906, 40926265650, 43896951826, 0, 0, 0, 18630613539, 23211909651, 27180312963,
  32373888019, 36344959651, 40926265635, 45507564051, 0, 0, 0, 0, 23211516436,
  27793175060, 32373936724, 36344865556, 40926257940, 43896951316, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 41373894501, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 40863142998, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40854701415, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371350, 0, 2553418838, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553357671
]⟩

private def group8_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006315151, group8_pathWords61, 3, [5, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group8_pathWords61.checked 18039006315151 = true from checked_of_cells (cells := group8_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w989, some w853, none, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w109,
  none, none, some w215, some w1113, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w1318, some w14, some w1761, some w1644, some w526,
  some w80, some w1037, none, none, some w183, some w51, some w15, some w1763, some w1871, none, some w85, some w204,
  none, none, none, some w158, some w111, some w3273, none, none, none, some w176, none, none,
  none, none, some w264, some w168, some w11354, none, some w1554, some w2175, none, none, none, none,
  none, some w146, some w169, none, some w1160, none, none, none, none, none, none, none,
  some w159, some w174, some w11509, none, none, none, none, none, none, none, none, some w200,
  some w167, some w1184, none, none, none, none, none, none, none, none, some w234, some w161,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w10040, some w7833, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6411, some w14745,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2284
]
private def group8_pathWords62 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690810145, 508219136545, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690797140,
  0, 0, 661982312020, 728121024820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630588961, 23211909921, 27182799393, 32373949729, 36344969761,
  40926266145, 45507564081, 0, 0, 14049315234, 18630613554, 23211909906, 27793175634, 31763696034,
  0, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27793171779,
  0, 0, 0, 45507564051, 0, 0, 0, 0, 23211909684,
  27793170740, 31762061364, 0, 40926257460, 45507564084, 0, 0, 0, 0,
  0, 27793174821, 32373871429, 0, 41373894501, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36945605718, 41378134134, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41373877607, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891121, 2843952417, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891124, 2723575860, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737137545
]⟩

private def group8_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006315175, group8_pathWords62, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group8_pathWords62.checked 18039006315175 = true from checked_of_cells (cells := group8_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, some w4636, none, none, some w3722, none, none, none,
  some w26, some w2, none, some w477, some w5068, none, some w354, some w50, none, none, none, some w25,
  none, some w4635, some w4197, none, some w3319, some w56, none, none, none, none, some w27, some w490,
  some w30902, none, some w4424, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w32007, none,
  none, none, none, none, none, none, none, some w39, some w3437, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w1318, some w14, some w2252, some w10169, none,
  some w2504, some w141, none, none, none, some w51, some w15, some w6901, some w851, some w913, some w124, some w142,
  none, none, none, some w158, some w111, some w4773, some w5260, some w881, some w123, some w93, none, none,
  none, none, some w4140, some w82, some w1322, some w5265, some w684, some w1276, none, none, none, none,
  none, some w752, some w86, none, some w1160, none, none, none, none, none, none, none,
  some w862, some w90, some w4365, some w679, none, none, none, none, none, none, none, some w1053,
  some w657, some w1357, none, none, none, none, none, none, none, none, some w1129, some w114,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w7787, none, some w3515, none, none, none, none, none,
  none, none, none, none, some w14705
]
private def group8_pathWords63 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 444690740545, 0, 0, 662021039425,
  0, 0, 0, 251665994770, 298089816850, 0, 444690813970, 508216707490, 0,
  662372242450, 728121033010, 0, 0, 0, 298089816595, 0, 444690732115, 508216650115,
  0, 661983160195, 728121032995, 0, 0, 0, 0, 371390558740, 444690731860,
  508207669780, 0, 654820221460, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 661983148150, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 653810287975, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630588961, 23211909921, 27793175873, 31762979361, 0,
  40926263841, 45507564321, 0, 0, 0, 18630613554, 23211909906, 27180370338, 32373953554,
  36344959906, 40926265650, 45507564306, 0, 0, 0, 18630613539, 23211909651, 27180312963,
  32373871699, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211516436,
  27793175060, 32373871444, 36344930836, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27793170741, 32373940549, 0, 41373894501, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36946711638, 40863142998, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 40854701415, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023367510, 0, 2553418838, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2585867623
]⟩

private def group8_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006315279, group8_pathWords63, 3, [5, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group8_pathWords63.checked 18039006315279 = true from checked_of_cells (cells := group8_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch23 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group8_seed0, group8_seed1, group8_seed2, group8_seed3, group8_seed4, group8_seed5, group8_seed6, group8_seed7, group8_seed8, group8_seed9, group8_seed10, group8_seed11, group8_seed12, group8_seed13, group8_seed14, group8_seed15, group8_seed16, group8_seed17, group8_seed18, group8_seed19, group8_seed20, group8_seed21, group8_seed22, group8_seed23, group8_seed24, group8_seed25, group8_seed26, group8_seed27, group8_seed28, group8_seed29, group8_seed30, group8_seed31, group8_seed32, group8_seed33, group8_seed34, group8_seed35, group8_seed36, group8_seed37, group8_seed38, group8_seed39, group8_seed40, group8_seed41, group8_seed42, group8_seed43, group8_seed44, group8_seed45, group8_seed46, group8_seed47, group8_seed48, group8_seed49, group8_seed50, group8_seed51, group8_seed52, group8_seed53, group8_seed54, group8_seed55, group8_seed56, group8_seed57, group8_seed58, group8_seed59, group8_seed60, group8_seed61, group8_seed62, group8_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end
