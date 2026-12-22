module
import all RamseyC11.EightEdgeEars.Part01
import all RamseyC11.CliqueEarChecking

import all RamseyC11.EightEdgeEars.Part02Segment012


section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group25_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w3693, some w1, some w2510, none, some w30748, none, some w6210, some w460, some w11, none, none,
  none, some w2509, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3315, some w184, some w0, none, none, none, none, some w4020, none,
  none, some w31759, some w2006, some w67, none, none, none, none, none, some w4023, none, none,
  none, none, none, none, none, none, none, none, some w3874, some w173, some w4419, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w9221, some w5813, some w27459, some w28234,
  some w3291, some w141, none, none, some w17, some w399, some w9220, some w26920, none, some w28233, some w3853, some w142,
  none, none, none, none, none, none, none, some w362, some w16, some w465, none, none,
  none, none, some w581, some w10159, none, some w2500, some w162, some w3071, none, none, none, none,
  none, some w720, some w11395, some w649, some w13084, none, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w772, some w6080, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2382
]
private def group25_pathWords0 : PathTable 10 := ⟨#[
  0, 156069628465, 251665994785, 298090799905, 0, 444942472225, 0, 595245482545, 663696523825,
  728121033265, 0, 0, 0, 298090799890, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  595245482515, 663696523795, 728121033235, 0, 0, 0, 0, 371406287140, 0,
  0, 595245478180, 663696519460, 728121028900, 0, 0, 0, 0, 0,
  444942455365, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 522009519190, 582407496790, 650858538070, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23212892961, 27793773601, 32625611809, 37202842401,
  41481032481, 45507564321, 0, 0, 15729124674, 18630615826, 23212892946, 27808904514, 0,
  37202842386, 41481032466, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 36899734035, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27808903460, 0, 36899729700, 40926261540, 45221228836, 0, 0, 0, 0,
  0, 27793756741, 32625594949, 36400468549, 40678658629, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2557891361, 2826326817, 0, 0, 0, 0, 0, 0,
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

private def group25_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26714831864599, group25_pathWords0, 3, [0, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group25_pathWords0.checked 26714831864599 = true from checked_of_cells (cells := group25_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w3693, some w1, some w2510, some w30294, none, none, some w6210, some w460, some w11, none, none,
  none, some w2509, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3315, some w184, some w0, none, none, none, none, some w4020, none,
  some w31197, some w1510, some w31826, none, none, none, none, none, none, some w4023, none, none,
  none, none, none, none, none, none, none, none, some w3874, some w173, some w4419, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w505, none, none, none, none, some w9332,
  some w959, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w362, some w16, some w465, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2655, none,
  none, none, none, some w1089, some w193, some w2531, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1223,
  some w9143, some w2115, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1966, some w427, none, none, none, none, none, none, none, none,
  none, some w2382
]
private def group25_pathWords1 : PathTable 10 := ⟨#[
  0, 156069628465, 251665994785, 298090799905, 361422752305, 0, 0, 595245482545, 663696523825,
  728121033265, 0, 0, 0, 298090799890, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  595245482515, 663696523795, 728121033235, 0, 0, 0, 0, 371406287140, 0,
  522009519700, 582407497300, 650858538580, 0, 0, 0, 0, 0, 0,
  444942455365, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 522009519190, 582407496790, 650858538070, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15711228961, 0, 0, 0, 0, 37202842657,
  41481032737, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 36899734035, 40926265875, 45221233171, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983070241, 0, 0, 0, 0,
  2306233377, 2557891617, 2826327073, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271560211, 2539995667, 2844221971, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586912376,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067641
]⟩

private def group25_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26714831866391, group25_pathWords1, 2, [0, 2, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group25_pathWords1.checked 26714831866391 = true from checked_of_cells (cells := group25_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w3693, some w1, some w2510, some w30329, none, none, some w6210, some w460, some w11, none, none,
  none, some w2509, some w30328, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3315, some w184, some w0, none, none, none, none, some w4020, none,
  none, none, none, none, none, none, none, none, none, some w4023, some w31196, some w2695,
  some w31825, none, none, none, none, none, none, none, some w3874, some w173, some w4419, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3971, none, none, some w9332,
  some w959, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w649, some w13084, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w509, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2869, none, none, some w1089, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, some w2381, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4756
]
private def group25_pathWords2 : PathTable 10 := ⟨#[
  0, 156069628465, 251665994785, 298090799905, 362515309345, 0, 0, 595245482545, 663696523825,
  728121033265, 0, 0, 0, 298090799890, 362515309330, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  595245482515, 663696523795, 728121033235, 0, 0, 0, 0, 371406287140, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444942455365, 522009519205, 582407496805, 650858538085, 0, 0, 0, 0, 0,
  0, 0, 522009519190, 582407496790, 650858538070, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 22657147681, 0, 0, 37202842657,
  41481032737, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 36400468549, 40678658629, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450746657, 0, 0,
  2306233377, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 2560823877, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586986104
]⟩

private def group25_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26714831872535, group25_pathWords2, 2, [0, 4, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group25_pathWords2.checked 26714831872535 = true from checked_of_cells (cells := group25_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w3693, some w1, some w2510, none, some w30573, none, some w6210, some w460, some w11, none, none,
  none, some w2509, none, some w30572, none, none, none, none, none, none, none, none,
  none, none, none, some w3315, some w184, some w0, none, none, none, none, some w4020, none,
  none, none, none, none, none, none, none, none, none, some w4023, none, some w127,
  some w2919, none, none, none, none, none, none, none, some w3874, some w173, some w4419, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w505, none, none, none, none, some w9332,
  some w959, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w362, some w16, some w465, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, some w7762, none,
  none, none, none, some w1089, some w193, some w2531, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1223,
  some w9143, some w6085, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1867, some w427, none, none, none, none, none, none, none, none,
  none, some w2382
]
private def group25_pathWords3 : PathTable 10 := ⟨#[
  0, 156069628465, 251665994785, 298090799905, 0, 434992882465, 0, 595245482545, 663696523825,
  728121033265, 0, 0, 0, 298090799890, 0, 434992882450, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  595245482515, 663696523795, 728121033235, 0, 0, 0, 0, 371406287140, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444942455365, 0, 591146403685, 655570913125, 0, 0, 0, 0, 0,
  0, 0, 522009519190, 582407496790, 650858538070, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15711228961, 0, 0, 0, 0, 37202842657,
  41481032737, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 36899734035, 40926265875, 45221233171, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983069729, 0, 0, 0, 0,
  2306233377, 2557891617, 2826327073, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271560211, 2539995667, 2844213779, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911864,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067641
]⟩

private def group25_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26714832126487, group25_pathWords3, 2, [0, 2, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group25_pathWords3.checked 26714832126487 = true from checked_of_cells (cells := group25_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w3693, some w1, some w2510, none, none, none, some w6210, some w460, some w11, none, none,
  none, some w2509, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3315, some w184, some w0, none, none, none, none, some w4020, some w30609,
  none, none, none, none, none, none, none, none, none, some w4023, none, none,
  none, none, none, none, none, none, none, none, some w3874, some w173, some w4419, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w505, none, none, none, none, some w9332,
  some w959, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w362, some w16, some w465, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14468, none,
  none, none, none, some w1089, some w193, some w2531, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1223,
  some w9143, some w17865, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w5499, some w2018, none, none, none, none, none, none, none, none,
  none, some w11175
]
private def group25_pathWords4 : PathTable 10 := ⟨#[
  0, 156069628465, 251665994785, 298090799905, 0, 0, 0, 595245482545, 663696523825,
  728121033265, 0, 0, 0, 298090799890, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  595245482515, 663696523795, 728121033235, 0, 0, 0, 0, 371406287140, 435830796580,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444942455365, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 522009519190, 582407496790, 650858538070, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15711228961, 0, 0, 0, 0, 37202842657,
  41481032737, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 36899734035, 40926265875, 45221233171, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 981947425, 0, 0, 0, 0,
  2306233377, 2557891617, 2826327073, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271560211, 2539995667, 2826256915, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586985848,
  2735883640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883641
]⟩

private def group25_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26714832388631, group25_pathWords4, 2, [0, 2, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group25_pathWords4.checked 26714832388631 = true from checked_of_cells (cells := group25_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w3693, some w1, some w2510, none, none, some w31203, some w6210, some w460, some w11, none, none,
  none, some w2509, none, none, none, none, none, none, none, none, none, none,
  none, none, some w31202, some w3315, some w184, some w0, none, none, none, none, some w4020, none,
  none, none, none, none, none, none, none, none, none, some w4023, some w198, some w2773,
  some w31821, none, none, none, none, none, none, none, some w3874, some w173, some w4419, none,
  none, none, none, none, none, none, none, some w6, some w256, some w3324, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w2566, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w27471, some w9332,
  some w959, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w348, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w850, some w8410, some w24631, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w14673, some w1307, none, none, none, none, none, none, none,
  none, none, some w5222
]
private def group25_pathWords5 : PathTable 10 := ⟨#[
  0, 156069628465, 251665994785, 298090799905, 0, 0, 522516251185, 595245482545, 663696523825,
  728121033265, 0, 0, 0, 298090799890, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 522516251155,
  595245482515, 663696523795, 728121033235, 0, 0, 0, 0, 371406287140, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444942455365, 509115306565, 577566347845, 650295579205, 0, 0, 0, 0, 0,
  0, 0, 522009519190, 582407496790, 650858538070, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 700386207895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 32657265697, 37202842657,
  41481032737, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1988731681,
  2256118561, 2540217121, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2318550375, 2586985831, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586985832
]⟩

private def group25_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26714898973207, group25_pathWords5, 2, [0, 6, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group25_pathWords5.checked 26714898973207 = true from checked_of_cells (cells := group25_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w3693, some w1, some w2510, none, some w30557, some w5069, some w6210, some w460, some w11, none, none,
  none, some w2509, none, none, none, none, none, none, none, none, none, some w3863,
  none, none, none, some w3315, some w184, some w0, none, none, none, none, some w4020, none,
  none, some w31748, some w4651, some w135, none, none, none, none, none, some w4023, none, none,
  none, none, none, none, none, none, none, none, some w3874, some w173, some w4419, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w9221, some w15003, some w820, some w9332,
  some w959, some w41, none, none, some w17, some w399, some w9220, none, none, none, none, none,
  none, none, none, some w134, some w7859, some w26702, some w10171, some w362, some w16, some w465, none, none,
  none, none, some w581, some w10159, none, some w28213, some w6488, some w474, none, none, none, none,
  none, some w720, some w11395, some w649, some w13084, some w588, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w24634
]
private def group25_pathWords6 : PathTable 10 := ⟨#[
  0, 156069628465, 251665994785, 298090799905, 0, 434908924465, 508218149425, 595245482545, 663696523825,
  728121033265, 0, 0, 0, 298090799890, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089878035, 0, 0, 0,
  595245482515, 663696523795, 728121033235, 0, 0, 0, 0, 371406287140, 0,
  0, 593530287700, 627395032660, 700391650900, 0, 0, 0, 0, 0,
  444942455365, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 522009519190, 582407496790, 650858538070, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23212892961, 27181812273, 31763634737, 37202842657,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 23212892946, 0, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 23211971091, 27181807779,
  31763634339, 36899734035, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27808903460, 0, 37097141844, 39252948564, 43798525524, 0, 0, 0, 0,
  0, 27793756741, 32625594949, 36400468549, 40678658629, 43774478181, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2542416164
]⟩

private def group25_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26715368735255, group25_pathWords6, 3, [0, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group25_pathWords6.checked 26715368735255 = true from checked_of_cells (cells := group25_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w1773, some w1, some w1697, none, none, none, some w31750, some w2312, some w117, none, none,
  none, some w1696, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3315, some w184, some w0, none, none, none, none, some w1877, none,
  none, none, none, none, none, none, none, none, none, some w1878, none, none,
  none, none, none, none, none, none, none, none, some w1906, some w173, some w4419, some w32744,
  none, none, none, none, none, none, none, some w1908, some w256, some w1960, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w1754, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w222, some w3537, some w756, some w4385, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w5588, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w12558, some w1942, some w612, some w926, none, none, none, none,
  none, none, none, some w2244, some w2205, some w351, none, none, none, none, none, none,
  none, none, some w1991, some w427, none, none, none, none, none, none, none, none,
  none, some w2382
]
private def group25_pathWords7 : PathTable 10 := ⟨#[
  0, 156069570865, 251665994785, 298089878305, 0, 0, 0, 593669542945, 634186519585,
  702637560865, 0, 0, 0, 298089878290, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  595245482515, 663696523795, 728121033235, 0, 0, 0, 0, 371391541540, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444706525765, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 518234645590, 582407496790, 650858538070, 723587769430, 0, 0, 0,
  0, 0, 0, 0, 595172935015, 655570912615, 724021953895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 723539730745,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32366470230, 36393002070, 40973182038, 45251372118, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  45221233209, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2033263702, 2301699158, 2586911830, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 2301773159, 2467448167, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 2468632184,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067641
]⟩

private def group25_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26715905606167, group25_pathWords7, 2, [5, 6, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group25_pathWords7.checked 26715905606167 = true from checked_of_cells (cells := group25_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w3865, none, none, none, some w765, some w13, none, none,
  some w26, some w2, some w824, none, none, none, some w764, some w12, none, none, none, some w25,
  some w3557, none, none, none, some w1336, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1897, some w2438, none, none, none, none, none,
  some w80, some w1346, none, none, some w1518, none, none, none, none, none, some w85, some w1367,
  none, none, none, none, none, none, none, none, some w1850, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, some w14455, some w14470, none,
  none, none, none, none, some w2163, some w17871, none, none, some w23403, none, none, none,
  none, none, some w398, some w4554, none, none, none, none, none, none, none, none,
  some w611, some w5228, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group25_pathWords8 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390554945, 0, 0, 0, 663696524065,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 0, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 298089816595, 371390554435, 0, 0,
  0, 663696523555, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11416261681, 14049315361, 0, 0, 0, 0, 0,
  40926266145, 45221233441, 0, 0, 15711228946, 0, 0, 0, 0,
  0, 40926266130, 45221233426, 0, 0, 0, 0, 0, 0,
  0, 0, 41481032723, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 713516353, 981951809, 0, 0, 0, 0,
  0, 2557891633, 2826327089, 0, 0, 878082210, 0, 0, 0,
  0, 0, 2557891602, 2826327058, 0, 0, 0, 0, 0,
  0, 0, 0, 2557891603, 2826327059, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group25_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26835090948655, group25_pathWords8, 2, [0, 1, 2, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group25_pathWords8.checked 26835090948655 = true from checked_of_cells (cells := group25_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, none, some w2906, none, none, some w765, some w13, none, none,
  none, some w10376, none, none, none, none, some w764, some w12, none, none, none, some w25,
  none, some w2005, none, none, none, none, none, none, none, none, some w77, some w8678,
  none, none, some w32325, some w1781, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1329, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1897, none, some w209, none, none, none, none,
  some w80, some w1346, none, none, none, some w26138, none, none, none, none, some w85, some w1367,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w28979, some w3550, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w11553, none, none,
  none, none, none, none, none, none, none, none, none, some w14458, none, some w8380,
  none, none, none, none, some w2163, some w17871, none, none, none, some w5205, none, none,
  none, none, some w24936, some w1641, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w5220, some w25447,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w7812
]
private def group25_pathWords9 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 444690740305, 0, 0, 663696524065,
  728121033505, 0, 0, 0, 288121915810, 0, 0, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 298089816595, 0, 444690732355, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690739540,
  0, 0, 663696511540, 728121020980, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 655554200935, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11416261681, 0, 18630613537, 0, 0, 0, 0,
  40926266145, 45221233441, 0, 0, 0, 18007619746, 0, 0, 0,
  0, 40926266130, 45221233426, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 41481031988, 45507563828, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43538278281, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714634833, 0, 1164413473, 0, 0, 0,
  0, 2557891633, 2826327089, 0, 0, 0, 1164413346, 0, 0,
  0, 0, 2592564498, 2844222738, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557890868, 2826326324, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719311753
]⟩

private def group25_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26560213041767, group25_pathWords9, 2, [0, 1, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group25_pathWords9.checked 26560213041767 = true from checked_of_cells (cells := group25_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, some w490,
  none, none, some w2006, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w505, some w372, none, none, none, none,
  some w3291, some w141, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1642, none, none, none, none, some w16, some w465, none, none,
  none, none, none, none, none, none, some w162, some w3071, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23414, some w8380,
  none, none, none, none, some w772, some w6080, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14483, none, none, none, none,
  some w4546, some w8446, none, none, none, none, none, none, none, none, some w2432, some w9170,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w7283
]
private def group25_pathWords10 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 444690731860,
  0, 0, 663696519460, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15711228961, 18630615841, 0, 0, 0, 0,
  41481032481, 45507564321, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 18630615571, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 0,
  0, 0, 0, 40926261540, 45221228836, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 895978017, 1164413473, 0, 0, 0,
  0, 2557891361, 2826326817, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413475, 0,
  0, 0, 0, 2557891619, 2826327075, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891364, 2826326820, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2721408905
]⟩

private def group25_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26835090948887, group25_pathWords10, 2, [0, 2, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group25_pathWords10.checked 26835090948887 = true from checked_of_cells (cells := group25_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, some w730, none, none, none, some w1277, some w50, none, none, none, some w25,
  some w1589, none, none, none, some w1336, some w56, none, none, none, none, some w27, none,
  some w401, none, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w372, some w14, none, none, none,
  none, none, none, none, some w1518, some w399, some w15, none, none, some w913, some w1821, some w88,
  none, none, none, some w1642, some w111, none, none, some w881, some w1850, some w93, none, none,
  none, none, some w1919, some w82, some w18517, some w1109, some w28642, none, none, none, none, none,
  none, some w2118, some w86, none, none, none, none, none, none, none, none, none,
  some w2120, some w90, some w1947, none, none, none, none, none, none, none, none, some w2124,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2202, some w23488, some w6046, none,
  none, none, none, none, none, none, none, some w23487, some w14521, none, none, none,
  none, none, none, none, none, none, some w17318
]
private def group25_pathWords11 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 0, 0, 0,
  663696523570, 728121033010, 0, 0, 0, 298089816595, 361154255395, 0, 0,
  0, 663696523555, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630615841, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 15711228946, 18630615826, 23211909906, 0, 0,
  36344959906, 41481032722, 45507564562, 0, 0, 0, 18630615571, 23211909651, 0,
  0, 36344959651, 41481032723, 45507564563, 0, 0, 0, 0, 23211946516,
  27793175060, 32383309396, 36946712148, 40973243988, 0, 0, 0, 0, 0,
  0, 27793760581, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32383308886, 36946711638, 40973243478, 0, 0, 0,
  0, 0, 0, 0, 0, 37096605031, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070226, 1097304626, 1450746642, 0,
  0, 0, 0, 0, 0, 0, 0, 1097304611, 1450746387,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450746388
]⟩

private def group25_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26835090949647, group25_pathWords11, 3, [1, 2, 3, 4]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group25_pathWords11.checked 26835090949647 = true from checked_of_cells (cells := group25_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells12 : List (Option (WordWitness 10)) := [
  none, none, some w166, some w697, none, none, some w2691, none, none, none, none, none,
  some w5600, none, some w4016, none, none, none, some w1277, some w50, none, none, none, some w25,
  some w3077, none, some w2614, none, some w1336, some w56, none, none, none, none, some w5058, none,
  some w265, none, none, none, none, none, none, none, none, some w4841, none, none,
  some w9491, some w374, none, none, none, none, none, none, some w4853, none, none, none,
  none, none, none, none, none, none, none, some w4856, some w15673, none, none, none,
  none, none, none, none, none, none, some w5352, none, none, none, none, none,
  none, none, none, none, none, some w5629, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w14877, some w209, some w1282, none, some w27425, some w4162,
  some w28636, none, none, none, some w18027, some w18075, some w26361, none, none, none, some w1821, some w88,
  none, none, none, some w1642, some w111, none, some w27424, some w3994, some w1850, some w93, none, none,
  none, none, some w563, some w5537, some w11393, some w1143, some w11543, some w546, none, none, none, none,
  none, some w675, some w5548, none, some w564, some w10340, none, none, none, none, none, none,
  some w725, some w5834, some w18916, none, none, none, none, none, none, none, none, some w781,
  some w15311, none, none, none, none, none, none, none, none, none, some w768, some w6508,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4973, some w14703, none, none, none, none, none, none, none,
  none, none, some w4319
]
private def group25_pathWords12 : PathTable 10 := ⟨#[
  0, 0, 217592587585, 298089816625, 0, 0, 517982086465, 0, 0,
  0, 0, 0, 211617810850, 0, 361102805410, 0, 0, 0,
  663696523570, 728121033010, 0, 0, 0, 298089816595, 361090352995, 0, 517981947235,
  0, 663696523555, 728121032995, 0, 0, 0, 0, 371390554900, 0,
  517981943380, 0, 0, 0, 0, 0, 0, 0, 0,
  444690739525, 0, 0, 663696384325, 728120893765, 0, 0, 0, 0,
  0, 0, 517982065750, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591131657575, 655556167015, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662013499000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696611334025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 13598418241, 18630613537, 23211909681, 0, 32382346561, 36945749313,
  40972281153, 0, 0, 0, 13226113186, 17505421730, 22568925346, 0, 0,
  0, 41481032722, 45507564562, 0, 0, 0, 18630615571, 23211909651, 0,
  32382207331, 36945610083, 41481032723, 45507564563, 0, 0, 0, 0, 23211909652,
  27793171220, 32382203476, 36945606228, 41481024020, 45507555860, 0, 0, 0, 0,
  0, 27793170757, 32373879109, 0, 40926126405, 45221093701, 0, 0, 0,
  0, 0, 0, 32373871702, 36945728598, 40972260438, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 40972141927, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43538208376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309100391, 2560758631, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585867896
]⟩

private def group25_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26560213045775, group25_pathWords12, 3, [6, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group25_pathWords12.checked 26560213045775 = true from checked_of_cells (cells := group25_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, some w137, none, none, none, none, none, none, none,
  some w26, some w2, some w136, none, none, none, some w1277, some w50, none, none, none, some w25,
  some w744, none, none, none, some w1336, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w833, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w372, some w3971, none, none, none,
  none, none, none, none, some w1518, some w399, some w5524, none, none, none, none, none,
  none, none, none, some w1642, some w18176, none, none, none, none, none, none, none,
  none, none, some w1919, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14455, some w14470, some w9098,
  some w2869, none, none, none, none, none, none, none, some w17229, some w11058, some w6046, none,
  none, none, none, none, none, none, none, some w23580, some w14521, none, none, none,
  none, none, none, none, none, none, some w17318
]
private def group25_pathWords13 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 362514326305, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 0, 0, 0,
  663696523570, 728121033010, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 663696523555, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630615841, 22657147681, 0, 0, 0,
  0, 0, 0, 0, 15711228946, 18630615826, 22657147666, 0, 0,
  0, 0, 0, 0, 0, 0, 18630615571, 22657147411, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211946516,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 713516353, 981951809, 1182311201, 1450746657, 0, 0,
  0, 0, 0, 0, 0, 981951506, 1182311186, 1450746642, 0,
  0, 0, 0, 0, 0, 0, 0, 1182310931, 1450746387,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450746388
]⟩

private def group25_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26835090956815, group25_pathWords13, 2, [0, 1, 2, 3, 4]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group25_pathWords13.checked 26835090956815 = true from checked_of_cells (cells := group25_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, none, some w3182, none, some w2697, some w765, some w13, none, none,
  none, none, none, some w11665, none, none, some w764, some w12, none, none, none, some w25,
  none, none, none, some w2512, some w31982, none, none, none, none, none, some w77, none,
  none, some w9460, some w31983, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w32308, some w2406,
  none, none, none, none, none, none, none, some w81, some w1329, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1897, some w2438, some w209, some w1282, some w26714, none, some w28206,
  some w80, some w1346, none, none, some w183, none, some w14955, some w26709, none, none, some w85, some w1367,
  none, none, none, some w1642, some w111, none, none, some w28205, some w4812, none, none, none,
  none, none, some w2210, some w168, none, some w2296, some w28635, none, none, none, none, none,
  none, some w2496, some w169, some w10232, some w28963, some w3691, none, none, none, none, none, none,
  some w2540, some w174, some w2342, some w3176, none, none, none, none, none, none, none, some w2678,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6049, none, none, some w2163, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1670
]
private def group25_pathWords14 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 434918561905, 0, 591131858545, 663696524065,
  728121033505, 0, 0, 0, 0, 0, 434917312930, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  591129961795, 655554471235, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591131670100, 655556179540, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 663691080790, 728115590230, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 655554200935, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11416261681, 14049315361, 18630613537, 23211909681, 27182409841, 0, 37081077361,
  40926266145, 45221233441, 0, 0, 14049315234, 0, 22600452514, 27182332066, 0,
  0, 40926266130, 45221233426, 0, 0, 0, 18630615571, 23211909651, 0,
  0, 37079180611, 41374147907, 0, 0, 0, 0, 0, 23211942196,
  27793170740, 0, 36945622612, 40972154452, 0, 0, 0, 0, 0,
  0, 27793691461, 32373871429, 36945729381, 41480692549, 45507224389, 0, 0, 0,
  0, 0, 0, 32382202966, 36945605718, 40972137558, 45507228758, 0, 0,
  0, 0, 0, 0, 0, 37078910311, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073201, 0,
  0, 2557891633, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2585867350
]⟩

private def group25_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26560213074471, group25_pathWords14, 3, [0, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group25_pathWords14.checked 26560213074471 = true from checked_of_cells (cells := group25_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells15 : List (Option (WordWitness 10)) := [
  none, none, some w166, some w697, none, none, none, some w2402, some w31984, none, none, none,
  some w5600, none, none, some w3867, none, none, some w1277, some w50, none, none, none, some w25,
  none, some w2996, none, some w2560, some w1336, some w56, none, none, none, none, some w5058, none,
  none, some w426, some w6214, none, none, none, none, none, none, some w4841, none, none,
  none, none, none, none, none, none, none, none, some w4853, none, some w9489, some w457,
  none, none, none, none, none, none, none, some w4856, some w15673, none, none, none,
  none, none, none, none, none, none, some w5352, none, none, none, none, none,
  none, none, none, none, none, some w5629, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w14877, some w209, some w1282, none, none, some w28207,
  some w4813, none, none, none, some w18027, none, some w14951, some w26674, none, none, some w1821, some w88,
  none, none, none, some w1642, some w111, some w26671, none, some w28204, some w1850, some w93, none, none,
  none, none, some w563, some w5537, none, some w10254, some w1226, none, none, none, none, none,
  none, some w675, some w5548, some w1218, some w28967, some w739, none, none, none, none, none, none,
  some w725, some w5834, some w761, some w19197, none, none, none, none, none, none, none, some w781,
  some w15311, none, none, none, none, none, none, none, none, none, some w768, some w6508,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1385, none, none,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w24742
]
private def group25_pathWords15 : PathTable 10 := ⟨#[
  0, 0, 217592587585, 298089816625, 0, 0, 0, 591132058945, 655556568385,
  0, 0, 0, 211617810850, 0, 0, 434885855650, 0, 0,
  663696523570, 728121033010, 0, 0, 0, 298089816595, 0, 434885007475, 0,
  591129761395, 663696523555, 728121032995, 0, 0, 0, 0, 371390554900, 0,
  0, 591129704020, 655554213460, 0, 0, 0, 0, 0, 0,
  444690739525, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982065750, 0, 663693169750, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591131657575, 655556167015, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662013499000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696611334025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 13598418241, 18630613537, 23211909681, 0, 0, 37081277761,
  41376245057, 0, 0, 0, 13226113186, 0, 22568995234, 27180365986, 0,
  0, 41481032722, 45507564562, 0, 0, 0, 18630615571, 23211909651, 27180312691,
  0, 37078980211, 41481032723, 45507564563, 0, 0, 0, 0, 23211909652,
  27793171220, 0, 37078922836, 41373890132, 0, 0, 0, 0, 0,
  0, 27793170757, 32373879109, 36945606501, 41480823109, 45507354949, 0, 0, 0,
  0, 0, 0, 32373871702, 36945728598, 40922911830, 45217879126, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 40972141927, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43538208376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1737073171, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2560758870
]⟩

private def group25_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26560213172751, group25_pathWords15, 3, [2, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group25_pathWords15.checked 26560213172751 = true from checked_of_cells (cells := group25_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1981, none, some w107, some w2562, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, some w426, some w6214, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w1831, some w91,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w26706, none, some w5562,
  some w418, some w41, none, none, some w17, some w399, some w15, none, none, some w246, some w6942, none,
  none, none, none, some w1642, some w111, some w2537, none, some w2149, some w16, some w465, none, none,
  none, none, some w581, some w22, none, some w10254, some w1226, none, none, none, none, none,
  none, some w720, some w21, some w1218, some w4008, some w189, none, none, none, none, none, none,
  some w763, some w23, some w181, some w3858, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w751, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6413
]
private def group25_pathWords16 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434910103345, 0, 591152960545, 655577469985,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591129704020, 655554213460, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 663693108310, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27181877041, 0, 37102179361,
  41397146657, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 0,
  36947060034, 40973591874, 0, 0, 0, 0, 18630615571, 23211909651, 27181881459,
  0, 36945811059, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 37078922836, 41373890132, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 36945606501, 41480819269, 45507351109, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40922850390, 45217817686, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560241, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586072696
]⟩

private def group25_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26835091079703, group25_pathWords16, 3, [0, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group25_pathWords16.checked 26835091079703 = true from checked_of_cells (cells := group25_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w1363, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, some w215, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w1661, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w2747, some w27199, some w1375,
  some w959, some w283, none, none, some w17, some w399, some w15, none, none, none, some w267, none,
  none, none, none, some w1642, some w111, none, some w2671, none, some w16, some w465, none, none,
  none, none, some w581, some w22, none, none, some w1587, some w1130, none, none, none, none,
  none, some w720, some w21, none, some w1160, none, none, none, none, none, none, none,
  some w763, some w23, some w3682, some w192, none, none, none, none, none, none, none, some w927,
  some w170, some w5045, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w193, some w2531, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4757
]
private def group25_pathWords17 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508218218545, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 661982312020, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 663623976295, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27181881393, 31763638321, 36344965681,
  41481032737, 43896951841, 0, 0, 15729124674, 18630615826, 23211909906, 0, 0,
  0, 41398265154, 0, 0, 0, 0, 18630615571, 23211909651, 0,
  31763638659, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 0, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 41373894501, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 41476498518, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 40853718375, 45148685671, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2557891617, 2826327073, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2722457481
]⟩

private def group25_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26835099337239, group25_pathWords17, 3, [0, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group25_pathWords17.checked 26835099337239 = true from checked_of_cells (cells := group25_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, none, some w853, none, some w765, some w13, none, none,
  none, some w2, none, none, none, none, some w764, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  none, none, some w215, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1329, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1897, some w2438, some w372, some w14, some w1761, some w15079, some w526,
  some w80, some w1346, none, none, some w183, some w399, some w15, none, some w1871, none, some w85, some w1367,
  none, none, none, some w1642, some w111, none, none, none, none, none, none, none,
  none, none, some w2210, some w168, none, none, some w1587, some w1130, none, none, none, none,
  none, some w2496, some w169, none, some w1160, none, none, none, none, none, none, none,
  some w2540, some w174, some w2342, none, none, none, none, none, none, none, none, some w2678,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w2163, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w3133
]
private def group25_pathWords18 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 0, 508219136545, 0, 663696524065,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 661982312020, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 655554200935, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11416261681, 14049315361, 18630615841, 23211909921, 27182799393, 31763696161, 36344969761,
  40926266145, 45221233441, 0, 0, 14049315234, 18630615826, 23211909906, 0, 31763696034,
  0, 40926266130, 45221233426, 0, 0, 0, 18630615571, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211942196,
  27793170740, 0, 0, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 27793691461, 32373871429, 0, 41373894501, 0, 0, 0, 0,
  0, 0, 0, 32382202966, 36945605718, 40972137558, 0, 0, 0,
  0, 0, 0, 0, 0, 37078910311, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891633, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2587391572
]⟩

private def group25_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26835099337255, group25_pathWords18, 3, [0, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group25_pathWords18.checked 26835099337255 = true from checked_of_cells (cells := group25_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, none, none, none, some w1277, some w50, none, none, none, some w25,
  none, none, none, none, some w1336, some w56, none, none, none, none, some w27, none,
  some w699, none, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w372, some w14, none, some w275, none,
  none, none, none, none, some w1518, some w399, some w15, some w8494, some w289, some w913, some w1821, some w88,
  none, none, none, some w1642, some w111, some w7871, some w1158, some w881, some w1850, some w93, none, none,
  none, none, some w1919, some w986, some w18439, none, none, none, none, none, none, none,
  none, some w2118, some w86, none, none, none, none, none, none, none, none, none,
  some w2120, some w90, some w1947, some w2081, none, none, none, none, none, none, none, some w2124,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3644, none, none, none,
  none, none, some w398, none, none, none, none, none, none, none, none, none,
  some w611
]
private def group25_pathWords19 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 0, 0,
  663696523570, 728121033010, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 663696523555, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630615841, 23211909921, 0, 31768290081, 0,
  0, 0, 0, 0, 15711228946, 18630615826, 23211909906, 27788579746, 31768290066,
  36344959906, 41481032722, 45507564562, 0, 0, 0, 18630615571, 23211909651, 27788579491,
  31768289811, 36344959651, 41481032723, 45507564563, 0, 0, 0, 0, 23211946516,
  27256304148, 31768326676, 0, 0, 0, 0, 0, 0, 0,
  0, 27793760581, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32383308886, 36946711638, 40973243478, 43789867126, 0, 0,
  0, 0, 0, 0, 0, 37096605031, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983061522, 0, 0, 0,
  0, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2557891603
]⟩

private def group25_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26835124503055, group25_pathWords19, 3, [1, 2, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group25_pathWords19.checked 26835124503055 = true from checked_of_cells (cells := group25_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, none, none, some w30916, some w1733, some w765, some w13, none, none,
  some w30134, some w30212, none, none, some w30915, some w3308, some w764, some w12, none, none, none, some w25,
  none, none, none, none, some w31765, some w1495, none, none, none, none, some w77, none,
  none, none, some w19725, some w5367, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1329, some w32745, none, none,
  none, none, none, none, none, none, some w94, some w1406, none, none, none, none,
  none, none, none, none, none, some w32743, none, none, none, none, none, none,
  none, none, none, none, none, some w1897, some w2438, some w209, some w1282, some w26715, some w3980, none,
  some w80, some w1346, none, none, some w1898, some w26172, some w26485, some w26712, some w5539, none, some w85, some w1367,
  none, none, none, some w1642, some w111, none, none, none, none, none, none, none,
  none, none, some w2210, some w168, none, none, some w28247, some w1588, none, none, none, none,
  none, some w2496, some w169, none, some w28252, some w7966, none, none, none, none, none, none,
  some w2540, some w174, some w2342, some w29664, none, none, none, none, none, none, none, some w2678,
  some w167, some w29667, none, none, none, none, none, none, none, none, some w2761, some w161,
  none, none, none, none, none, none, none, none, none, some w29662, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w12700
]
private def group25_pathWords20 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 0, 508218747025, 581519485585, 663696524065,
  728121033505, 0, 0, 224789047570, 298089877810, 0, 0, 508218677410, 581519481250,
  663696524050, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 623483774275, 696213005635, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 623620159060, 696616777300, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 655554200935, 723989513575, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 726154892920, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 723539735065,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11416261681, 14049315361, 18630613537, 23211909681, 27182409873, 31763671697, 0,
  40926266145, 45221233441, 0, 0, 14049315090, 18630617362, 23211970866, 27182340258, 31763667362,
  0, 40926266130, 45221233426, 0, 0, 0, 18630615571, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211942196,
  27793170740, 0, 0, 38967735892, 43513312852, 0, 0, 0, 0,
  0, 27793691461, 32373871429, 0, 38976259941, 43538548581, 0, 0, 0,
  0, 0, 0, 32382202966, 36945605718, 40972137558, 45249344598, 0, 0,
  0, 0, 0, 0, 0, 37078910311, 41373877607, 45249414503, 0,
  0, 0, 0, 0, 0, 0, 0, 38960125560, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  45221233433, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2826327090
]⟩

private def group25_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26560481477159, group25_pathWords20, 3, [1, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group25_pathWords20.checked 26560481477159 = true from checked_of_cells (cells := group25_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w30069, some w166, some w1697, none, none, none, none, some w31784, some w2469, none, none,
  some w30165, some w1696, none, none, some w30906, some w2999, some w1277, some w50, none, none, none, some w25,
  none, none, some w30905, some w2837, some w1336, some w56, none, none, none, none, some w9421, none,
  none, none, some w15658, some w419, none, none, none, none, none, some w9433, none, none,
  none, none, none, none, none, none, none, none, some w9445, none, none, none,
  none, none, none, none, none, none, none, some w9469, some w15673, some w9500, none, none,
  none, none, none, none, none, none, some w5352, some w446, none, none, none, none,
  none, none, none, none, none, some w19914, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w14877, some w116, some w4568, none, none, none,
  none, none, none, none, some w613, some w121, some w4567, some w26677, some w7340, none, some w1821, some w88,
  none, none, none, some w1642, some w111, some w26672, some w6118, none, some w1850, some w93, none, none,
  none, none, some w656, some w26901, none, none, some w18815, some w1036, none, none, none, none,
  none, some w773, some w27435, none, some w18806, some w1110, none, none, none, none, none, none,
  some w832, some w28228, some w18916, some w29674, none, none, none, none, none, none, none, some w870,
  some w15311, some w795, none, none, none, none, none, none, none, none, some w972, some w6508,
  none, none, none, none, none, none, none, none, none, some w29660, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w5228
]
private def group25_pathWords21 : PathTable 10 := ⟨#[
  0, 152916419905, 217592587585, 298089878305, 0, 0, 0, 0, 632073708865,
  696749876545, 0, 0, 247639462930, 298089878290, 0, 0, 508216711330, 581519358370,
  663696523570, 728121033010, 0, 0, 0, 298089816595, 0, 0, 508216649875,
  581519354515, 663696523555, 728121032995, 0, 0, 0, 0, 371391541780, 0,
  0, 0, 631673222740, 696113460820, 0, 0, 0, 0, 0,
  444706529605, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 518234707030, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 595173918055, 655556167015, 724022936935, 0, 0,
  0, 0, 0, 0, 0, 0, 662013499000, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 723539726905,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 13598418241, 18630611745, 23211971361, 0, 0, 0,
  0, 0, 0, 0, 15442793490, 18630611730, 23211971346, 27180374178, 31763544482,
  0, 41481032722, 45507564562, 0, 0, 0, 18630615571, 23211909651, 27180312723,
  31763540627, 0, 41481032723, 45507564563, 0, 0, 0, 0, 23211880980,
  27794158100, 0, 0, 39504606804, 43546867284, 0, 0, 0, 0,
  0, 27792712005, 32389669189, 0, 39479576421, 43507091301, 0, 0, 0,
  0, 0, 0, 32366531670, 37198369878, 40972260438, 45251433558, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 40972141927, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43538208376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  45221232953, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2826327059
]⟩

private def group25_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26561286783503, group25_pathWords21, 3, [2, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group25_pathWords21.checked 26561286783503 = true from checked_of_cells (cells := group25_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w1773, some w1, some w1697, none, none, some w30914, some w1592, some w2312, some w117, none, none,
  none, some w1696, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, some w184, some w0, none, none, none, none, some w1877, none,
  none, none, some w15658, some w419, none, none, none, none, none, some w1878, none, none,
  none, none, none, none, none, none, none, none, some w1906, none, none, none,
  none, none, none, none, none, none, none, some w1908, some w256, some w1960, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w1754, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w3979, some w1375,
  some w959, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w5588, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6395, some w751, some w193, some w2531, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2244, some w2205, some w351, none, none, none, none, none, none,
  none, none, some w1991, some w427, none, none, none, none, none, none, none, none,
  none, some w4757
]
private def group25_pathWords22 : PathTable 10 := ⟨#[
  0, 156069570865, 251665994785, 298089878305, 0, 0, 508218214705, 581519452465, 634186519585,
  702637560865, 0, 0, 0, 298089878290, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371391541540, 0,
  0, 0, 631673222740, 696113460820, 0, 0, 0, 0, 0,
  444706525765, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 518234645590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 595172935015, 655570912615, 724021953895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 723539730745,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 31763638577, 36344965681,
  41481032737, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  45221233209, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985227313,
  2271560241, 2557891617, 2826327073, 0, 0, 0, 0, 0, 0,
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

private def group25_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26836164690455, group25_pathWords22, 2, [0, 6, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group25_pathWords22.checked 26836164690455 = true from checked_of_cells (cells := group25_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w1697, none, none, some w30917, some w807, some w765, some w13, none, none,
  none, some w1696, none, none, none, none, some w764, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  none, none, some w15658, some w419, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1329, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1897, some w2438, some w116, some w4568, some w26721, some w1901, some w526,
  some w80, some w1346, none, none, some w183, some w121, some w4567, none, some w27202, some w1573, some w85, some w1367,
  none, none, none, some w1642, some w111, none, none, none, none, none, none, none,
  none, none, some w2210, some w168, none, none, some w18815, some w1036, none, none, none, none,
  none, some w2496, some w169, none, some w18806, some w1110, none, none, none, none, none, none,
  some w2540, some w174, some w2342, none, none, none, none, none, none, none, none, some w2678,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w8380,
  none, none, none, none, some w2163, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w24569
]
private def group25_pathWords23 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089878305, 0, 0, 508219197985, 581519514145, 663696524065,
  728121033505, 0, 0, 0, 298089878290, 0, 0, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 631673222740, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 655554200935, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11416261681, 14049315361, 18630611745, 23211971361, 27182860833, 31763700257, 36344969761,
  40926266145, 45221233441, 0, 0, 14049315234, 18630611730, 23211971346, 0, 31763699874,
  36344969634, 40926266130, 45221233426, 0, 0, 0, 18630615571, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211942196,
  27793170740, 0, 0, 39504606804, 43546867284, 0, 0, 0, 0,
  0, 27793691461, 32373871429, 0, 39479576421, 43507091301, 0, 0, 0,
  0, 0, 0, 32382202966, 36945605718, 40972137558, 0, 0, 0,
  0, 0, 0, 0, 0, 37078910311, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413473, 0, 0, 0,
  0, 2557891633, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2477291092
]⟩

private def group25_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26836164690471, group25_pathWords23, 3, [0, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group25_pathWords23.checked 26836164690471 = true from checked_of_cells (cells := group25_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w15583, some w70, some w15660, none, none, none,
  some w26, some w2, some w30429, none, some w15582, some w69, some w15659, some w50, none, none, none, none,
  some w30428, none, none, none, some w1336, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  some w31787, some w825, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3140, some w130, some w372, some w14, some w15010, some w320, some w1818,
  some w28348, none, none, none, some w1518, some w399, some w15, some w15009, some w328, some w903, some w1821, some w88,
  none, none, none, none, some w26486, some w26903, none, none, some w1850, some w93, none, none,
  none, none, some w1919, some w82, none, none, none, none, none, none, none, none,
  none, some w2118, some w86, none, some w28334, some w3172, none, none, none, none, none, none,
  some w2120, some w90, some w1947, some w1770, none, none, none, none, none, none, none, some w2124,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6046, none,
  none, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w10047
]
private def group25_pathWords24 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 508225430305, 581519909665, 637105906465,
  0, 0, 0, 251665994770, 298089816850, 371391545650, 0, 508225430290, 581519909650,
  637105906450, 728121033010, 0, 0, 0, 0, 371391545635, 0, 0,
  0, 663696523555, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 635960985445, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9571886401, 15729124673, 18630615841, 23211909921, 27189093153, 31764095777, 36344994353,
  39819119153, 0, 0, 0, 15711228946, 18630615826, 23211909906, 27189093138, 31764095762,
  36344994354, 41481032722, 45507564562, 0, 0, 0, 0, 23211971603, 27794161955,
  0, 0, 41481032723, 45507564563, 0, 0, 0, 0, 23211946516,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793760581, 32373940549, 0, 39749060453, 43776575333, 0, 0, 0,
  0, 0, 0, 32383308886, 36946711638, 40973243478, 43789883510, 0, 0,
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

private def group25_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26699799478799, group25_pathWords24, 3, [1, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group25_pathWords24.checked 26699799478799 = true from checked_of_cells (cells := group25_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w30431, none, some w30923, some w8048, some w765, some w13, none, none,
  none, none, some w30430, none, none, none, some w764, some w12, none, none, none, some w25,
  none, none, some w30922, some w255, some w31792, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, none, none,
  some w31789, some w1151, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1329, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1897, some w2438, some w209, some w1156, some w26906, some w27207, some w4592,
  some w80, some w1346, none, none, some w183, none, some w1174, some w26905, none, none, some w85, some w1367,
  none, none, none, some w1642, some w111, some w26743, some w1432, some w2542, some w28347, none, none, none,
  none, none, some w2210, some w168, none, none, none, none, none, none, none, none,
  none, some w2496, some w169, none, some w28337, some w3683, none, none, none, none, none, none,
  some w2540, some w174, some w2342, some w2818, none, none, none, none, none, none, none, some w2678,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1786, none, none, none, some w2163, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w6412
]
private def group25_pathWords25 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 371391546145, 0, 508225430065, 581519909425, 663696524065,
  728121033505, 0, 0, 0, 0, 371391546130, 0, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 298089816595, 0, 0, 508225430035,
  581519909395, 637105906195, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 636480030565, 696108287845, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 655554200935, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11416261681, 14049315361, 18630613537, 23211885345, 27794162465, 31764089377, 36344994337,
  40926266145, 45221233441, 0, 0, 14049315234, 0, 23211885330, 27794162450, 0,
  0, 40926266130, 45221233426, 0, 0, 0, 18630615571, 23211909651, 27189092883,
  31764095507, 36344994339, 39819119139, 0, 0, 0, 0, 0, 23211942196,
  27793170740, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793691461, 32373871429, 0, 39781566309, 43541694309, 0, 0, 0,
  0, 0, 0, 32382202966, 36945605718, 40972137558, 43506767990, 0, 0,
  0, 0, 0, 0, 0, 37078910311, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450744353, 0, 0,
  0, 2557891633, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2560758597
]⟩

private def group25_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26562360525351, group25_pathWords25, 3, [0, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group25_pathWords25.checked 26562360525351 = true from checked_of_cells (cells := group25_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w19504, none, none, some w1277, some w50, none, none, none, none,
  none, some w19503, none, none, some w1336, some w56, none, none, none, none, some w27, none,
  some w19552, some w689, some w19741, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w19735, some w1170,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3140, some w130, some w372, some w14, none, some w12914, some w350,
  some w13078, none, none, none, some w1518, some w399, some w15, some w18360, some w12913, some w360, some w13077, some w88,
  none, none, none, none, none, some w18361, some w18522, none, some w1850, some w93, none, none,
  none, none, some w1919, some w18303, some w1332, some w3988, some w18829, none, none, none, none, none,
  none, some w2118, some w86, none, none, none, none, none, none, none, none, none,
  some w2120, some w90, some w1947, some w4380, none, none, none, none, none, none, none, some w2124,
  some w113, some w2172, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w17365,
  none, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165
]
private def group25_pathWords26 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444706668850, 0, 0,
  663696523570, 728121033010, 0, 0, 0, 0, 0, 444706668835, 0,
  0, 663696523555, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508308369940, 581525189140, 641687237140, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 641042983030, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9571886401, 15729124673, 18630615841, 23211909921, 0, 31769273121, 36345324321,
  40105452321, 0, 0, 0, 15711228946, 18630615826, 23211909906, 27794166802, 31769273106,
  36345324306, 40105452306, 45507564562, 0, 0, 0, 0, 0, 27794166803,
  32389808419, 0, 41481032723, 45507564563, 0, 0, 0, 0, 23211946516,
  27272032788, 31769375252, 36345324308, 40105452308, 0, 0, 0, 0, 0,
  0, 27793760581, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32383308886, 36946711638, 40973243478, 43776317558, 0, 0,
  0, 0, 0, 0, 0, 37096605031, 41391572327, 43789867399, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1704502034,
  0, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270
]⟩

private def group25_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26701946962447, group25_pathWords26, 3, [1, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group25_pathWords26.checked 26701946962447 = true from checked_of_cells (cells := group25_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, none, some w19508, none, none, some w765, some w13, none, none,
  none, none, none, some w19507, none, none, some w764, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w19550, some w1092, some w19739, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w19737, some w1304,
  none, none, none, none, none, none, none, some w81, some w1329, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1897, some w2438, some w209, some w1282, some w1025, some w18525, some w5014,
  some w80, some w1346, none, none, some w183, none, none, some w1043, some w18524, none, some w85, some w1367,
  none, none, none, some w1642, some w111, none, some w18444, some w1217, some w18827, none, none, none,
  none, none, some w2210, some w18301, some w1791, some w2600, some w18828, none, none, none, none, none,
  none, some w2496, some w169, none, none, none, none, none, none, none, none, none,
  some w2540, some w174, some w2342, some w3169, none, none, none, none, none, none, none, some w2678,
  some w167, some w2450, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17364, none, none, some w17624, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1670
]
private def group25_pathWords27 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 444706669345, 0, 0, 663696524065,
  728121033505, 0, 0, 0, 0, 0, 444706669330, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  508308365620, 581525184820, 641687232820, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 641075423350, 696108030070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 655554200935, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11416261681, 14049315361, 18630613537, 23211909681, 27792851745, 32389808929, 36345324081,
  40926266145, 45221233441, 0, 0, 14049315234, 0, 0, 27792851730, 32389808914,
  0, 40926266130, 45221233426, 0, 0, 0, 18630615571, 23211909651, 0,
  31769272851, 36345324051, 40105452051, 0, 0, 0, 0, 0, 23211942196,
  27272028468, 31769370932, 36345324084, 40105452084, 0, 0, 0, 0, 0,
  0, 27793691461, 32373871429, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32382202966, 36945605718, 40972137558, 43541436534, 0, 0,
  0, 0, 0, 0, 0, 37078910311, 41373877607, 43506751879, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1704501809, 0,
  0, 2506590753, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2585867350
]⟩

private def group25_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26564508008999, group25_pathWords27, 3, [0, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group25_pathWords27.checked 26564508008999 = true from checked_of_cells (cells := group25_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, none, some w31184, none, some w1277, some w50, none, none, none, none,
  none, none, some w31183, none, some w1336, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w30983, some w846,
  some w31820, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1030, some w1017, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1518, none, none, none, some w27437, none, some w1821, some w88,
  none, none, none, none, none, none, some w27438, none, some w1850, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w113, some w3548, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3805, none, none, none,
  some w24061, none, some w24613, some w4554, none, none, none, none, none, none, some w6056, none,
  some w611, some w5228, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2871, some w936, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w5786
]
private def group25_pathWords28 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 518238060850, 0,
  663696523570, 728121033010, 0, 0, 0, 0, 0, 0, 518238060835,
  0, 663696523555, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 509366968645, 581592883525, 646269051205, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15711228946, 0, 0, 0, 32389878802,
  0, 41481032722, 45507564562, 0, 0, 0, 0, 0, 0,
  32389878803, 0, 41481032723, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41391572327, 43776305543, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 982930450, 0, 0, 0,
  1989714706, 0, 2524488466, 2826327058, 0, 0, 0, 0, 0,
  0, 2023117843, 0, 2557891603, 2826327059, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586920295, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866665
]⟩

private def group25_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26706241929743, group25_pathWords28, 2, [1, 2, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group25_pathWords28.checked 26706241929743 = true from checked_of_cells (cells := group25_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, none, none, some w31188, none, some w765, some w13, none, none,
  none, none, none, none, some w31187, none, some w764, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, some w30981, some w416,
  some w31818, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1329, some w799, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1897, none, none, none, none, some w902, none,
  some w80, some w1346, none, none, none, none, none, none, some w917, none, some w85, some w1367,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w167, some w2763, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, some w6832, none, none,
  none, none, some w24060, none, some w24612, some w1537, none, none, none, none, none, none,
  some w24137, none, some w3810, some w4322, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2434, some w2588, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w10055
]
private def group25_pathWords29 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 0, 518238061345, 0, 663696524065,
  728121033505, 0, 0, 0, 0, 0, 0, 518238061330, 0,
  663696524050, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 509366899525, 581592814405, 646268982085, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 655554200935, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11416261681, 0, 0, 0, 0, 32369885985, 0,
  40926266145, 45221233441, 0, 0, 0, 0, 0, 0, 32369885970,
  0, 40926266130, 45221233426, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41373877607, 43541424519, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714495025, 0, 0, 0, 0, 1989714481,
  0, 2524488241, 2841985825, 0, 0, 0, 0, 0, 0,
  2023117874, 0, 2557891634, 2841985810, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586002791, 2719171943,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719171945
]⟩

private def group25_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26568802976295, group25_pathWords29, 2, [0, 1, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group25_pathWords29.checked 26568802976295 = true from checked_of_cells (cells := group25_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w4842, none, none, some w152, some w11, none, none,
  none, some w2, none, none, none, none, some w151, none, none, none, none, some w3301,
  some w195, some w3560, none, none, some w184, some w0, none, none, none, none, some w7, some w109,
  none, none, some w3881, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w505, some w372, some w14, some w6115, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w26318, some w3972, some w554, none, none, none, none, none, none,
  none, none, some w581, some w22, none, none, none, none, none, none, none, none,
  none, some w146, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14469, some w23606,
  some w2869, some w149, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w23607, some w23733, some w14560, none, none,
  none, none, none, none, none, none, some w4963, some w6394, none, none, none, none,
  none, none, none, none, none, some w12528
]
private def group25_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 444690879025, 0, 0, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  654820287250, 0, 0, 0, 0, 320385470995, 371390562835, 444690878995, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 654820119460, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15711228961, 18630615841, 23211909921, 27793179937, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 20006195731, 23211950611, 27793179155,
  0, 0, 0, 0, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793174821, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 981951777, 1250387233, 1450746657, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1250387235, 1450746915,
  1737114131, 0, 0, 0, 0, 0, 0, 0, 0,
  1450746660, 1737109796, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737109797
]⟩

private def group25_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27247407809175, group25_pathWords30, 2, [0, 2, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group25_pathWords30.checked 27247407809175 = true from checked_of_cells (cells := group25_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, none, some w4027, none, some w152, some w11, none, none,
  none, some w2, none, none, none, none, some w151, none, none, none, none, none,
  some w195, none, some w3082, none, some w184, some w0, none, none, none, none, some w7, none,
  some w72, none, none, none, none, none, none, none, none, some w4, none, none,
  some w3089, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w1764, some w5262, some w290,
  some w959, some w41, none, none, some w17, some w399, some w15, none, none, some w292, some w1201, none,
  none, none, none, some w4139, some w3972, some w554, some w27430, some w4797, some w16, some w465, none, none,
  none, none, some w581, some w22, some w3402, some w266, some w5847, none, none, none, none, none,
  none, some w720, some w21, some w5552, some w6492, none, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1814, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5783
]
private def group25_pathWords31 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 0, 517984313905, 0, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 517984313875,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654816918085, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27793179185, 32374019617, 36344996641,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 0,
  36344996626, 40926267954, 0, 0, 0, 0, 20024091155, 23211950611, 27793179155,
  32384573971, 36947976723, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 32383247956, 36946650708, 40973182548, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 36341627461, 40926067269, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985258273,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2560823911
]⟩

private def group25_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27247407811095, group25_pathWords31, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group25_pathWords31.checked 27247407811095 = true from checked_of_cells (cells := group25_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w2689, none, some w2561, some w152, some w11, none, none,
  none, some w2, none, none, none, none, some w151, none, none, none, none, none,
  some w195, some w2034, none, some w2045, some w184, some w0, none, none, none, none, some w7, none,
  none, some w97, some w2463, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w2266, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w3974, none, some w290,
  some w959, some w41, none, none, some w17, some w399, some w15, none, none, some w292, some w1201, none,
  none, none, none, none, some w3972, some w554, none, some w28215, some w16, some w465, none, none,
  none, none, some w581, some w22, none, some w3541, some w343, none, none, none, none, none,
  none, some w720, some w21, some w284, some w4366, none, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, some w9959, none,
  none, some w149, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14560, none, none,
  some w4546, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612
]
private def group25_pathWords32 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 435043201585, 0, 591167648305, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 435043201555, 0,
  591167648275, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 655570925140, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654748918870, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27190200097, 0, 36344996641,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 0,
  36344996626, 40926267954, 0, 0, 0, 0, 0, 23211950611, 27793179155,
  0, 37116867091, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 37095634516, 41390601812, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 36946650981, 40921807429, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 977626913, 0, 0, 1737073441, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1737114131, 0, 0, 2557891619, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830
]⟩

private def group25_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27247407874583, group25_pathWords32, 3, [0, 2, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group25_pathWords32.checked 27247407874583 = true from checked_of_cells (cells := group25_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells33 : List (Option (WordWitness 10)) := [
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
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w7262, none, none, some w2068, none, none, none,
  none, none, none, none, none, none, some w612
]
private def group25_pathWords33 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737110085, 0, 0, 2557678149, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830
]⟩

private def group25_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27247407940119, group25_pathWords33, 3, [4, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group25_pathWords33.checked 27247407940119 = true from checked_of_cells (cells := group25_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, none, some w2180, none, some w2228, some w11, none, none,
  none, some w2, none, none, some w2179, none, some w2227, none, none, none, none, none,
  some w195, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  some w2366, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w1661, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w3829, some w18437, some w290,
  some w959, some w3296, none, none, some w17, some w399, some w15, some w3828, some w18436, some w292, some w5037, some w3295,
  none, none, none, none, some w3972, some w554, none, none, some w16, some w465, none, none,
  none, none, some w581, some w22, none, none, none, none, none, none, none, none,
  none, some w720, some w21, none, some w6505, some w4826, none, none, none, none, none, none,
  some w763, some w23, some w3682, some w192, none, none, none, none, none, none, none, some w927,
  some w170, some w5045, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w11067, none, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w11172
]
private def group25_pathWords34 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 0, 508226536225, 0, 662589375265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508226536210, 0,
  662589375250, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662533539685, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 663623976295, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27190199073, 31764153121, 36344996641,
  41481032737, 44114084641, 0, 0, 15729124674, 18630615826, 23211909906, 27190199058, 31764153106,
  36344996626, 41411835954, 44114084626, 0, 0, 0, 0, 23211950611, 27793179155,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 41408497509, 44058249061, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 41476498518, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 40853718375, 45148685671, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1420395297, 0, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2592281157
]⟩

private def group25_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27247416197655, group25_pathWords34, 3, [0, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group25_pathWords34.checked 27247416197655 = true from checked_of_cells (cells := group25_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, none, some w132, none, some w152, some w11, none, none,
  none, some w2, none, none, some w131, none, some w151, none, none, none, none, none,
  some w195, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w2805, some w245, some w3277, some w290,
  some w959, some w41, none, none, some w17, some w399, some w2884, some w258, some w3276, some w292, some w1201, none,
  none, none, none, none, some w3972, some w554, none, none, some w16, some w465, none, none,
  none, none, some w581, some w22, none, none, none, none, none, none, none, none,
  none, some w720, some w21, none, some w1484, some w734, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2869, none, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2381
]
private def group25_pathWords35 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 0, 508224447265, 0, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211582241, 27188110113, 31764030241, 36344996641,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 23211582226, 27188110098, 31764030226,
  36344996626, 40926267954, 0, 0, 0, 0, 0, 23211950611, 27793179155,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450746657, 0, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2560823877
]⟩

private def group25_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27247424586263, group25_pathWords35, 3, [0, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group25_pathWords35.checked 27247424586263 = true from checked_of_cells (cells := group25_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells36 : List (Option (WordWitness 10)) := [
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
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1814, none, some w7803, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group25_pathWords36 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 0, 0, 0, 0, 1985258273,
  0, 2555683617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group25_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27247441363479, group25_pathWords36, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group25_pathWords36.checked 27247441363479 = true from checked_of_cells (cells := group25_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w1774, some w1, some w3, some w415, none, some w30928, some w2559, some w152, some w11, none, none,
  none, some w2, none, none, none, none, some w151, none, none, none, none, some w3863,
  some w195, none, some w30927, some w1956, some w184, some w0, none, none, none, none, some w7, none,
  none, none, some w4651, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w1764, some w27211, some w290,
  some w959, some w41, none, none, some w17, some w399, some w15, none, none, some w292, some w1201, none,
  none, none, none, some w134, some w3972, some w554, some w2808, some w4791, some w16, some w465, none, none,
  none, none, some w581, some w22, none, none, some w6488, some w474, none, none, none, none,
  none, some w720, some w21, none, some w10256, some w588, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w4546, some w8446, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6081
]
private def group25_pathWords37 : PathTable 10 := ⟨#[
  0, 178365221425, 251665994785, 298089816865, 371390562865, 0, 508226474545, 581519970865, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  654820287250, 0, 0, 0, 0, 298089878035, 371390562835, 0, 508226474515,
  581519970835, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 627395032660, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27793179185, 31764154657, 36344996641,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 0,
  36344996626, 40926267954, 0, 0, 0, 0, 18630611475, 23211950611, 27793179155,
  31764156947, 36344998179, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 0, 39252948564, 43798525524, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 39212189541, 43774478181, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2557891619, 2826327075, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826327081
]⟩

private def group25_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27247944679959, group25_pathWords37, 3, [2, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group25_pathWords37.checked 27247944679959 = true from checked_of_cells (cells := group25_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w1773, some w15512, some w1697, some w415, none, some w30930, some w2091, some w460, some w2620, none, none,
  none, some w1696, none, none, some w30929, some w2090, none, some w2619, none, none, none, none,
  some w195, none, none, none, some w184, some w0, none, none, none, none, some w1877, none,
  none, none, none, none, none, none, none, none, none, some w1878, none, none,
  some w31782, some w3327, none, none, none, none, none, none, some w1906, none, none, none,
  none, none, none, none, none, none, none, some w1908, none, some w1960, none, none,
  none, none, none, none, none, none, none, some w89, none, none, none, none,
  none, none, none, none, none, some w1754, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w4568, some w26753, some w3833, some w27783,
  some w959, some w41, none, none, some w18060, some w121, some w4567, some w26752, some w3661, some w18623, none, some w5292,
  none, none, none, none, some w3972, some w554, none, none, some w16, some w465, none, none,
  none, none, some w156, some w4577, none, none, none, none, none, none, none, none,
  none, some w191, some w3986, none, some w28318, some w8612, none, none, none, none, none, none,
  some w222, some w4168, some w28300, some w4385, none, none, none, none, none, none, none, some w272,
  none, some w187, none, none, none, none, none, none, none, none, some w347, some w8620,
  none, none, none, none, none, none, none, none, none, some w5588, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1106, none, none, none, none, some w2531, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w9171
]
private def group25_pathWords38 : PathTable 10 := ⟨#[
  0, 156069570865, 247639462945, 298089878305, 371390562865, 0, 508226474785, 581519971105, 663696523825,
  705825379105, 0, 0, 0, 298089878290, 0, 0, 508226474770, 581519971090,
  0, 705825379090, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371391541540, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444706525765, 0, 0, 631667066725, 704932054885, 0, 0, 0, 0,
  0, 0, 518234645590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 595172935015, 0, 724021953895, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 723539730745,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211971361, 27190137633, 31764157217, 36344998193,
  41481032737, 45507564577, 0, 0, 15477466434, 18630611730, 23211971346, 27190137618, 31764157202,
  36344998194, 0, 44114086194, 0, 0, 0, 0, 23211950611, 27793179155,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211880740,
  27794157860, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32389665349, 0, 39498450789, 44060739429, 0, 0, 0,
  0, 0, 0, 32366470230, 37198308438, 39479191670, 45251372118, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 0, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 45418305144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  45221233209, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450742561, 0, 0,
  0, 0, 2826327073, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2828210757
]⟩

private def group25_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26973603643927, group25_pathWords38, 3, [0, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group25_pathWords38.checked 26973603643927 = true from checked_of_cells (cells := group25_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells39 : List (Option (WordWitness 10)) := [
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
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w23564, none, none, none, none,
  some w12624, none, none, none, none, none, none, none, none, none, some w3381
]
private def group25_pathWords39 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1168668195, 0,
  0, 0, 0, 2560967187, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2586912340
]⟩

private def group25_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27797163624983, group25_pathWords39, 3, [2, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group25_pathWords39.checked 27797163624983 = true from checked_of_cells (cells := group25_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w632, some w1, some w241, none, some w231, some w59, none, some w1380, some w11, none, none,
  none, some w240, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, some w184, some w0, none, none, none, none, some w125, none,
  some w145, none, some w122, none, none, none, none, none, none, some w4, none, none,
  some w1531, some w18, none, none, none, none, none, none, some w225, none, none, none,
  none, none, none, none, none, none, none, some w331, some w19778, none, none, none,
  none, none, none, none, none, none, some w567, none, none, none, none, none,
  none, none, none, none, none, some w909, none, none, none, none, none, none,
  none, none, none, none, none, some w17977, some w505, some w14934, some w2492, some w987, some w3161, some w188,
  some w353, some w41, none, none, some w17, some w14933, some w2491, none, some w3160, none, some w363, none,
  none, none, none, none, none, some w2887, some w424, none, some w16, some w465, none, none,
  none, none, some w18239, some w22, some w18520, some w3845, some w18921, some w165, none, none, none, none,
  none, some w720, some w21, none, some w160, some w2348, none, none, none, none, none, none,
  some w18519, some w3406, some w18920, none, none, none, none, none, none, none, none, some w18780,
  some w3168, none, none, none, none, none, none, none, none, none, some w5038, some w2990,
  none, none, none, none, none, none, none, none, none, some w5293, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3807, none, some w6416, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w14721
]
private def group25_pathWords40 : PathTable 10 := ⟨#[
  0, 156138763825, 251665994785, 299196965665, 0, 444690940465, 517983327265, 0, 654818563105,
  728121033265, 0, 0, 0, 299196965650, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 389104939300, 0,
  517985415460, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 663696380485, 728120889925, 0, 0, 0, 0,
  0, 0, 517985280310, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591183090535, 655607599975, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662836426360, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 709778171785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9758602801, 15711228961, 18698691361, 24319058721, 27793183777, 32374088481, 36946990113,
  40926290721, 45507564577, 0, 0, 15729124674, 18698691346, 24319058706, 0, 32374088466,
  0, 40926290706, 0, 0, 0, 0, 0, 0, 27793900051,
  32374080019, 0, 40926265875, 45221233171, 0, 0, 0, 0, 24301154596,
  27793174820, 32385675556, 36949078308, 40975610148, 45507555620, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 40926122565, 45221089861, 0, 0, 0,
  0, 0, 0, 32385540406, 36948943158, 40975474998, 0, 0, 0,
  0, 0, 0, 0, 0, 37132309351, 41427276647, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41427285624, 44361135736,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44361279369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1985622308, 0, 2589339940, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2589205351
]⟩

private def group25_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27797163627031, group25_pathWords40, 3, [3, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group25_pathWords40.checked 27797163627031 = true from checked_of_cells (cells := group25_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, none, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, some w97, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w987, some w1466, some w8558,
  some w353, some w41, none, none, some w17, some w399, some w15, none, none, none, some w363, none,
  none, none, none, some w2286, none, some w2887, some w424, some w2760, some w16, some w465, none, none,
  none, none, some w581, some w22, none, some w502, some w1325, none, none, none, none, none,
  none, some w720, some w21, some w284, some w6494, none, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6839,
  none, none, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w24748
]
private def group25_pathWords41 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 0, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27793183777, 32374080049, 36949094961,
  40926290721, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 0,
  0, 40926290706, 0, 0, 0, 0, 18699809299, 0, 27793900051,
  32374080019, 36949094931, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 36345360676, 40926290724, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 36946650981, 40973182821, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1168738081, 0, 0, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2560976676
]⟩

private def group25_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27797163688471, group25_pathWords41, 3, [0, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group25_pathWords41.checked 27797163688471 = true from checked_of_cells (cells := group25_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, none, some w107, some w2562, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, some w184, some w0, none, none, none, none, some w7, some w3184,
  none, some w3087, some w31995, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w3314, some w1831, some w91,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w505, none, none, some w2388, none, none,
  some w28648, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2887, none, none, some w16, some w465, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w181, some w3858, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4622, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23423, none,
  none, some w23855, none, none, some w6417, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23905, none, none,
  some w12624, some w8446, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612, some w10079, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25297
]
private def group25_pathWords42 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 0, 591152960545, 655577469985,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 436635906340,
  0, 591185522980, 655610032420, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591183090550, 663693108310, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15711228961, 0, 0, 27289744161, 0, 0,
  40975627041, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 27793900051,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 40922850390, 45217817686, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44361136009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 931812385, 0, 0, 1705538337, 0,
  0, 2589356833, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1737118755, 0, 0, 2560967187, 2826327075, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830, 2826118230, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2772580233
]⟩

private def group25_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27797163754007, group25_pathWords42, 2, [0, 2, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group25_pathWords42.checked 27797163754007 = true from checked_of_cells (cells := group25_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w2699, some w460, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, some w63, none, some w572, some w184, some w0, none, none, none, none, some w7, none,
  none, none, some w122, none, none, none, none, none, none, some w4, none, some w127,
  some w2919, none, none, none, none, none, none, none, some w5, none, some w2095, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w202, some w3150, some w1466, some w8559,
  some w4805, some w41, none, none, some w17, some w399, some w203, some w3390, none, none, some w5029, none,
  none, none, none, none, some w6104, some w2887, some w424, some w28217, some w16, some w465, none, none,
  none, none, some w581, some w22, none, some w502, some w1325, none, none, none, none, none,
  none, some w720, some w21, some w6141, some w896, none, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, some w2381, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1867
]
private def group25_pathWords43 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 591185527345, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  591185527315, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 655570913125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654783363670, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 22675039009, 27186996001, 32374080049, 36949095457,
  40924193569, 45507564577, 0, 0, 15729124674, 18630615826, 22675038994, 27186995986, 0,
  0, 40924193554, 0, 0, 0, 0, 0, 24319050259, 27793900051,
  32374080019, 37134746131, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 36345360676, 40926290724, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 37095622501, 41390589797, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 2560823877, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911864
]⟩

private def group25_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27797163885079, group25_pathWords43, 3, [4, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group25_pathWords43.checked 27797163885079 = true from checked_of_cells (cells := group25_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, some w5069, some w148, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w3863,
  none, some w63, none, none, some w184, some w0, none, none, none, none, some w7, some w2157,
  none, none, some w122, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4135, some w505, some w372, some w14, some w987, some w1466, some w7913,
  some w353, some w41, none, none, some w17, some w399, some w15, none, none, none, some w363, none,
  none, none, none, some w134, some w7859, some w2887, some w424, some w3404, some w16, some w465, none, none,
  none, none, some w581, some w22, some w6123, some w502, some w1325, some w474, none, none, none, none,
  none, some w720, some w21, none, some w10256, some w588, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w193, some w2531, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6081
]
private def group25_pathWords44 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 508218149425, 581519448625, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089878035, 0, 444690940435, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 444682287700,
  0, 0, 654820651300, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147827761, 15711228961, 18630615841, 23211909921, 27793183777, 32374080049, 36345385521,
  40926290721, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 0,
  0, 40926290706, 0, 0, 0, 0, 18630611475, 23211971091, 27793900051,
  32374080019, 36345385491, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 32365427284, 36345360676, 40926290724, 43798525524, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 39212189541, 43774478181, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2557891617, 2826327073, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826327081
]⟩

private def group25_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27797700493847, group25_pathWords44, 3, [0, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group25_pathWords44.checked 27797700493847 = true from checked_of_cells (cells := group25_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w1773, some w15512, some w1697, none, some w231, none, none, some w460, some w11, none, none,
  none, some w1696, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, some w184, some w0, none, none, none, none, some w1877, none,
  some w30949, some w3566, none, some w3575, none, none, none, none, none, some w1878, none, none,
  none, none, none, none, none, none, none, none, some w1906, none, some w31780, some w3574,
  none, none, none, none, none, none, none, some w1908, none, some w1960, none, none,
  none, none, none, none, none, none, none, some w89, none, none, none, none,
  none, none, none, none, none, some w1754, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w4568, some w987, some w27235, some w3841,
  some w959, some w3687, none, none, some w18060, some w121, some w4567, none, some w27234, some w3989, none, some w3857,
  none, none, none, none, none, some w2887, some w424, none, some w16, some w465, none, none,
  none, none, some w156, some w26786, some w5004, some w18625, none, some w5294, none, none, none, none,
  none, some w191, some w3986, none, none, none, none, none, none, none, none, none,
  some w222, some w4168, some w28317, some w4385, none, none, none, none, none, none, none, some w272,
  some w28298, some w187, none, none, none, none, none, none, none, none, some w347, some w8620,
  none, none, none, none, none, none, none, none, none, some w5588, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w23856, none, none, none, some w2531, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w926
]
private def group25_pathWords45 : PathTable 10 := ⟨#[
  0, 156069570865, 247639462945, 298089878305, 0, 444690940465, 0, 0, 663696523825,
  728121033265, 0, 0, 0, 298089878290, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371391541540, 0,
  508325081380, 581526171940, 0, 710406648100, 0, 0, 0, 0, 0,
  444706525765, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 518234645590, 0, 631666747510, 709778184310, 0, 0, 0,
  0, 0, 0, 0, 595172935015, 0, 724021953895, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 723539730745,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211971361, 27793183777, 31770317601, 36345385761,
  41481032737, 44400415521, 0, 0, 15477466434, 18630611730, 23211971346, 0, 31770317586,
  36345385746, 0, 44400415506, 0, 0, 0, 0, 0, 27793900051,
  32374080019, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211880740,
  27288744228, 31770358052, 36345385764, 0, 44400415524, 0, 0, 0, 0,
  0, 27792708165, 32389665349, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32366470230, 37198308438, 39498131574, 45251372118, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 39479171719, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 45418305144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  45221233209, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1705546529, 0,
  0, 0, 2826327073, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2838570070
]⟩

private def group25_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27523359457815, group25_pathWords45, 3, [0, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group25_pathWords45.checked 27523359457815 = true from checked_of_cells (cells := group25_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w3693, some w1, some w2510, none, some w30752, none, some w6210, some w460, some w11, none, none,
  none, some w2509, none, none, none, none, none, none, none, none, none, none,
  none, some w30751, none, some w3315, some w184, some w0, none, none, none, none, some w4020, none,
  none, some w2912, some w122, none, none, none, none, none, none, some w4023, none, none,
  none, none, none, none, none, none, none, none, some w3874, some w173, some w4419, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w9221, some w26921, some w27461, some w3993,
  some w353, some w41, none, none, some w17, some w399, some w9220, none, none, some w3992, some w363, none,
  none, none, none, none, none, some w2887, some w27460, some w362, some w16, some w465, none, none,
  none, none, some w581, some w10159, none, some w502, some w5023, none, none, none, none, none,
  none, some w720, some w11395, some w649, some w13084, none, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w23908, none, none, some w14681, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612
]
private def group25_pathWords46 : PathTable 10 := ⟨#[
  0, 156069628465, 251665994785, 298090799905, 0, 444942598705, 0, 595245482545, 663696523825,
  728121033265, 0, 0, 0, 298090799890, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444942598675, 0,
  595245482515, 663696523795, 728121033235, 0, 0, 0, 0, 371406287140, 0,
  0, 590396141860, 654820651300, 0, 0, 0, 0, 0, 0,
  444942455365, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 522009519190, 582407496790, 650858538070, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23212892961, 27808912417, 32625738289, 36899758881,
  40926290721, 45507564577, 0, 0, 15729124674, 18630615826, 23212892946, 0, 0,
  36899758866, 40926290706, 0, 0, 0, 0, 0, 0, 27793900051,
  32625738259, 36899734035, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27808903460, 0, 36345360676, 40640327972, 0, 0, 0, 0, 0,
  0, 27793756741, 32625594949, 36400468549, 40678658629, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1738056481, 0,
  0, 2540020513, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830
]⟩

private def group25_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨27814343492119, group25_pathWords46, 3, [0, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group25_pathWords46.checked 27814343492119 = true from checked_of_cells (cells := group25_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w390, none, some w460, some w11, none, none,
  some w26, some w2, some w285, none, some w977, none, some w1277, some w50, none, none, none, none,
  none, none, some w205, none, some w184, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  some w834, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w1249, some w749, some w1523,
  some w959, some w41, none, none, some w1518, some w399, some w15, some w1035, some w1445, some w2341, some w1821, some w88,
  none, none, none, none, none, none, some w3064, some w512, some w16, some w465, none, none,
  none, none, some w1919, some w82, none, none, some w1315, none, none, none, none, none,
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
private def group25_pathWords47 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 517986402865, 0, 663696523825,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 517986402610, 0,
  663696523570, 728121033010, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27793175105, 32374150177, 36950065713,
  41481032737, 45507564577, 0, 0, 15711228946, 18630615826, 23211909906, 27793174850, 32374150162,
  36950065458, 41481032722, 45507564562, 0, 0, 0, 0, 0, 0,
  32386662931, 36950065683, 40926265875, 45221233171, 0, 0, 0, 0, 23211946516,
  27793175060, 0, 0, 40926589460, 0, 0, 0, 0, 0,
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

private def group25_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨28896675250719, group25_pathWords47, 3, [1, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group25_pathWords47.checked 28896675250719 = true from checked_of_cells (cells := group25_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w713, none, some w765, some w13, none, none,
  none, some w2, none, none, some w712, none, some w764, some w12, none, none, none, none,
  none, none, some w205, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w448, some w6924, some w1287,
  some w80, some w1346, none, none, some w17, some w399, some w15, none, some w7360, some w1314, some w85, some w1367,
  none, none, none, none, none, none, some w3064, some w512, some w16, some w465, none, none,
  none, none, some w581, some w22, none, none, some w639, none, none, none, none, none,
  none, some w720, some w21, some w618, some w1240, none, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2283, some w2531, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group25_pathWords48 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 517986403105, 0, 663696524065,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 517986403090, 0,
  663696524050, 728121033490, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27793175585, 32386663201, 36950065953,
  40926266145, 45221233441, 0, 0, 15729124674, 18630615826, 23211909906, 0, 32386663186,
  36950065938, 40926266130, 45221233426, 0, 0, 0, 0, 0, 0,
  32386662931, 36950065683, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 0, 40926589220, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 36350136901, 40926589509, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2590327585, 2826327073, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group25_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨28896675250743, group25_pathWords48, 3, [0, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group25_pathWords48.checked 28896675250743 = true from checked_of_cells (cells := group25_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w390, none, some w2224, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, some w184, some w0, none, none, none, none, some w7, none,
  some w1985, none, some w2006, some w67, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w5813, some w2293, some w4356,
  some w3291, some w141, none, none, some w17, some w399, some w15, some w373, some w2292, none, some w3853, some w142,
  none, none, none, none, none, none, some w3064, some w512, some w16, some w465, none, none,
  none, none, some w581, some w22, some w18521, some w3407, some w162, some w3071, none, none, none, none,
  none, some w720, some w21, some w618, some w1240, none, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, none, some w10052, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group25_pathWords49 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 517986402865, 0, 654825444385,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517986398500, 0, 663696519460, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27793773601, 32374149921, 36350153761,
  41481032481, 45507564321, 0, 0, 15729124674, 18630615826, 23211909906, 27793175874, 32374149906,
  0, 41481032466, 45507564306, 0, 0, 0, 0, 0, 0,
  32386662931, 36950065683, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 32386658596, 36950061348, 40926261540, 45221228836, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 36350136901, 40926589509, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 0, 2590322980, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group25_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨28896675250967, group25_pathWords49, 3, [3, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group25_pathWords49.checked 28896675250967 = true from checked_of_cells (cells := group25_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells50 : List (Option (WordWitness 10)) := [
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
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, some w2381, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1867
]
private def group25_pathWords50 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 2560823877, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911864
]⟩

private def group25_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨28896675512855, group25_pathWords50, 3, [4, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group25_pathWords50.checked 28896675512855 = true from checked_of_cells (cells := group25_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w390, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, some w62, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w483, some w749, some w1523,
  some w959, some w41, none, none, some w17, some w399, some w15, none, none, none, none, none,
  none, none, none, some w3144, none, none, some w3064, some w512, some w16, some w465, none, none,
  none, none, some w581, some w22, some w6466, none, some w639, some w326, none, none, none, none,
  none, some w720, some w21, some w618, some w1240, none, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7251,
  none, none, none, none, some w1759, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4123
]
private def group25_pathWords51 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517986402865, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27181750833, 32374150177, 36950065713,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18633818643, 0, 0,
  32386662931, 36950065683, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 32247096916, 0, 40926589220, 43774408276, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 36350136901, 40926589509, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164613665, 0, 0, 0,
  0, 2557911841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557911844
]⟩

private def group25_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨28896679445015, group25_pathWords51, 3, [0, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group25_pathWords51.checked 28896679445015 = true from checked_of_cells (cells := group25_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w390, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w3709, none,
  some w3443, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w1661, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w505, none, none, none, some w4787, none,
  some w959, some w283, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3064, none, some w16, some w465, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w170, some w5045, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4180, none, none,
  none, none, none, none, none, none, none, none, none, none, some w8378, none,
  none, none, some w5213, none, some w6418, some w2531, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17482, none,
  some w2872, some w8446, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2113, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6874
]
private def group25_pathWords52 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517986402865, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509650080325, 0, 663161606725, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 663623976295, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15711228961, 0, 0, 0, 32273486881, 0,
  41481032737, 43896951841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  32386662931, 0, 40926265875, 45221233171, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40853718375, 45148685671, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44648502153, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 947278881, 0, 0, 0, 1990820641,
  0, 2590475041, 2826327073, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2024166435, 0, 2590327315, 2826327075, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553431399, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2790531977
]⟩

private def group25_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨28896683639319, group25_pathWords52, 2, [0, 2, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group25_pathWords52.checked 28896683639319 = true from checked_of_cells (cells := group25_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w132, none, some w460, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, some w205, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w4330, some w245, some w3982, some w1523,
  some w4000, some w41, none, none, some w17, some w399, some w4565, some w258, some w3981, none, some w4173, none,
  none, none, none, none, some w4333, none, some w3064, some w512, some w16, some w465, none, none,
  none, none, some w581, some w22, none, none, some w639, none, none, none, none, none,
  none, some w720, some w21, some w618, some w1240, some w734, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w10011, none, some w1759, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group25_pathWords53 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508224447265, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 22690571041, 27188110113, 32285041441, 36950065713,
  40874976033, 45507564577, 0, 0, 15729124674, 18630615826, 22690571026, 27188110098, 32285041426,
  0, 40874976018, 0, 0, 0, 0, 0, 23263199763, 0,
  32386662931, 36950065683, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 0, 40926589220, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 36350136901, 40926589509, 43774150501, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2024166433,
  0, 2557911841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group25_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨28896692027927, group25_pathWords53, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group25_pathWords53.checked 28896692027927 = true from checked_of_cells (cells := group25_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w390, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, none, some w749, some w1523,
  some w959, some w41, none, none, some w17, some w399, some w15, none, none, none, none, none,
  none, none, none, none, none, none, some w3064, some w512, some w16, some w465, none, none,
  none, none, some w581, some w22, some w484, none, some w639, none, none, none, none, none,
  none, some w720, some w5258, some w618, some w5842, none, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, some w12456, none,
  none, none, some w850, none, some w1759, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w10000, none,
  some w10030, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group25_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517986402865, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 0, 32374150177, 36950065713,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  32386662931, 36950065683, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 31819706660, 0, 40926589220, 0, 0, 0, 0, 0,
  0, 27793756741, 32323605061, 36350136901, 40913539653, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 981881889, 0, 0, 0, 1988731681,
  0, 2557911841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2019901971, 0, 2556772883, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group25_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨28896742359575, group25_pathWords54, 3, [0, 2, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group25_pathWords54.checked 28896742359575 = true from checked_of_cells (cells := group25_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3302, none, some w390, some w148, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w3863,
  none, none, some w205, none, some w184, some w0, none, none, none, none, some w7, none,
  some w3189, none, some w4651, some w135, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w505, some w372, none, none, some w749, none,
  some w959, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w134, none, none, some w3064, none, some w16, none, none, none,
  none, none, none, none, some w6470, none, some w639, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w35, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23447, some w786,
  none, none, some w10011, none, some w1759, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17261, none, none, some w24070, none,
  some w2872, none, none, none, none, none, none, none, some w515, none, some w4123, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group25_pathWords55 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361473993265, 0, 517986402865, 581519448625, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089878035, 0, 0, 517986402835,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517846836820, 0, 627395032660, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15711228961, 18630615841, 0, 0, 32374150177, 0,
  41481032737, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 0, 0,
  32386662931, 0, 40926265875, 0, 0, 0, 0, 0, 0,
  0, 32365586004, 0, 40926589220, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 979863841, 1164413217, 0, 0, 2024166433,
  0, 2557911841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164612115, 0,
  0, 1990758931, 0, 2590327315, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 0, 2557911844, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group25_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨28897212121623, group25_pathWords55, 2, [0, 2, 3, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group25_pathWords55.checked 28897212121623 = true from checked_of_cells (cells := group25_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w1773, some w15512, some w1697, none, none, some w390, none, some w460, some w11, none, none,
  none, some w1696, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, some w184, some w0, none, none, none, none, some w1877, none,
  none, none, none, none, none, none, none, none, none, some w1878, some w30992, some w4031,
  none, some w4040, none, none, none, none, none, none, some w1906, none, none, none,
  none, none, none, none, none, none, none, some w1908, some w31778, some w1960, none, none,
  none, none, none, none, none, none, none, some w89, none, none, none, none,
  none, none, none, none, none, some w1754, none, none, none, none, none, none,
  none, none, none, none, none, none, some w150, none, none, none, some w749, none,
  some w959, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3064, none, some w16, some w465, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w28316, some w187, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w5588, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17226, none,
  none, none, some w24071, none, some w193, some w6079, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17482, none,
  some w2872, some w8446, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2205, some w12703, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6078
]
private def group25_pathWords56 : PathTable 10 := ⟨#[
  0, 156069570865, 247639462945, 298089878305, 0, 0, 517986402865, 0, 663696523825,
  728121033265, 0, 0, 0, 298089878290, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371391541540, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444706525765, 509634351685, 581608608325, 0, 714987475525, 0, 0, 0, 0,
  0, 0, 518234645590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 595172935015, 631666731655, 724021953895, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 723539730745,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15442793505, 0, 0, 0, 32374150177, 0,
  41481032737, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  32386662931, 0, 40926265875, 45221233171, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 39498115719, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  45221233209, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 967201825, 0, 0, 0, 1990759201,
  0, 2557891617, 2792919841, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2024166435, 0, 2590327315, 2826327075, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2467448167, 2838644071,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2790531385
]⟩

private def group25_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨28622871085591, group25_pathWords56, 2, [0, 2, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group25_pathWords56.checked 28622871085591 = true from checked_of_cells (cells := group25_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, none, some w390, none, some w152, some w11, none, none,
  none, some w2, none, none, none, none, some w151, none, none, none, none, none,
  some w195, none, some w205, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w1764, some w749, some w290,
  some w959, some w41, none, none, some w17, some w399, some w15, none, none, some w292, some w1201, none,
  none, none, none, none, some w3972, some w554, some w3064, some w512, some w16, some w465, none, none,
  none, none, some w581, some w22, none, none, some w639, none, none, none, none, none,
  none, some w720, some w21, some w618, some w1240, none, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1814, none, some w1759, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group25_pathWords57 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 0, 517986402865, 0, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 517986402835,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27793179185, 32374150177, 36344996641,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 0,
  36344996626, 40926267954, 0, 0, 0, 0, 0, 23211950611, 27793179155,
  32386662931, 36950065683, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 0, 40926589220, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 36350136901, 40926589509, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985258273,
  0, 2557911841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group25_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨29446431064599, group25_pathWords57, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group25_pathWords57.checked 29446431064599 = true from checked_of_cells (cells := group25_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, some w390, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, some w205, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, some w122, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w987, some w749, some w1523,
  some w353, some w41, none, none, some w17, some w399, some w15, none, none, none, some w363, none,
  none, none, none, none, none, some w2887, some w3064, some w512, some w16, some w465, none, none,
  none, none, some w581, some w22, none, some w502, some w639, none, none, none, none, none,
  none, some w720, some w21, some w618, some w1240, none, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w10011, none, some w1759, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group25_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 517986402865, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 517986402835,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27793183777, 32374150177, 36950065713,
  40926290721, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 0,
  0, 40926290706, 0, 0, 0, 0, 0, 0, 27793900051,
  32386662931, 36950065683, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 36345360676, 40926589220, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 36350136901, 40926589509, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2024166433,
  0, 2557911841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group25_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨29996186878487, group25_pathWords58, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group25_pathWords58.checked 29996186878487 = true from checked_of_cells (cells := group25_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, none, some w76, some w765, some w13, none, none,
  none, some w2, none, none, none, some w75, some w764, some w12, none, none, none, none,
  none, none, none, some w28, some w184, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w448, none, some w18784,
  some w80, some w1346, none, none, some w17, some w399, some w15, none, none, some w18783, some w85, some w1367,
  none, none, none, none, none, none, none, some w3284, some w16, some w465, none, none,
  none, none, some w581, some w22, none, none, none, none, none, none, none, none,
  none, some w720, some w21, none, some w583, none, none, none, none, none, none, none,
  some w763, some w471, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, some w4528, none, none,
  none, none, none, some w250, some w14702, none, none, none, none, none, none, none,
  none, some w1021, some w3810, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1868
]
private def group25_pathWords59 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 0, 591218950945, 663696524065,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 591218950930,
  663696524050, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27793175585, 0, 37168169761,
  40926266145, 45221233441, 0, 0, 15729124674, 18630615826, 23211909906, 0, 0,
  37168169746, 40926266130, 45221233426, 0, 0, 0, 0, 0, 0,
  0, 37168169491, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36409779286, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609647153, 0, 0, 0, 0, 0,
  2271560481, 2558145569, 0, 0, 0, 0, 0, 0, 0,
  0, 2271560466, 2557891634, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587121272
]⟩

private def group25_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨31095698506295, group25_pathWords59, 3, [0, 1, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group25_pathWords59.checked 31095698506295 = true from checked_of_cells (cells := group25_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w147, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, some w184, some w0, none, none, none, none, some w7, none,
  none, some w630, some w2006, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w5813, some w281, some w1707,
  some w3291, some w141, none, none, some w17, some w399, some w15, some w373, none, some w1706, some w3853, some w142,
  none, none, none, none, none, none, none, some w3284, some w16, some w465, none, none,
  none, none, some w581, some w22, none, some w28221, some w162, some w3071, none, none, none, none,
  none, some w720, some w21, none, some w583, none, none, none, none, none, none, none,
  some w763, some w471, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, none, some w772, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612
]
private def group25_pathWords60 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 591218950705, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591218946340, 663696519460, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27793773601, 32373953569, 36951184161,
  41481032481, 45507564321, 0, 0, 15729124674, 18630615826, 23211909906, 27793175874, 0,
  36951184146, 41481032466, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 37168169491, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 37168165156, 40926261540, 45221228836, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36409779286, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  0, 2557891361, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830
]⟩

private def group25_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨31095698506519, group25_pathWords60, 3, [0, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group25_pathWords60.checked 31095698506519 = true from checked_of_cells (cells := group25_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w143, some w147, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w664,
  none, none, none, some w28, some w184, some w0, none, none, none, none, some w7, none,
  none, none, some w62, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w5250, some w4782, some w837,
  some w959, some w41, none, none, some w17, some w399, some w15, none, none, none, none, none,
  none, none, none, some w26173, some w3269, none, some w248, some w3284, some w16, some w465, none, none,
  none, none, some w581, some w22, none, some w7361, some w584, some w326, none, none, none, none,
  none, some w720, some w21, none, some w583, none, none, none, none, none, none, none,
  some w763, some w471, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, none, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2433
]
private def group25_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508218087985, 591218950705, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298091905555, 0, 0, 0,
  591218950675, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27181742641, 31763630641, 36951184417,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18630738451, 23213998611, 0,
  31763630499, 37168169491, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 34917217876, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36409779286, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 0, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2558144804
]⟩

private def group25_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨31095702700567, group25_pathWords61, 3, [0, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group25_pathWords61.checked 31095702700567 = true from checked_of_cells (cells := group25_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w4837, none, some w132, some w147, some w4034, some w11, none, none,
  none, some w2, none, none, some w131, none, some w4033, none, none, none, none, none,
  some w3703, none, none, some w28, some w184, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w5251, some w3277, some w5551,
  some w959, some w41, none, none, some w17, some w399, some w15, some w5805, some w3276, some w5550, some w11476, none,
  none, none, none, none, some w26490, some w6116, none, some w3284, some w16, some w465, none, none,
  none, none, some w581, some w22, none, none, none, none, none, none, none, none,
  none, some w720, some w21, some w7900, some w583, some w734, none, none, none, none, none, none,
  some w763, some w471, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w11066, none, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2381
]
private def group25_pathWords62 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371423986225, 0, 508224447265, 591218950705, 653999448865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  653999448850, 0, 0, 0, 0, 0, 371423986195, 0, 0,
  591218950675, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27187979041, 31764030241, 35524158241,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 27187979026, 31764030226,
  35524158226, 40874965554, 0, 0, 0, 0, 0, 23213916691, 27826602515,
  0, 37168169491, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 35468322661, 40930316869, 43774150501, 0, 0, 0,
  0, 0, 0, 32383247446, 36409779286, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1418175265, 0, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2560823877
]⟩

private def group25_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨31095715283479, group25_pathWords62, 3, [0, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group25_pathWords62.checked 31095715283479 = true from checked_of_cells (cells := group25_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group25_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1453, none, some w147, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w218, none, some w28, some w184, some w0, none, none, none, none, some w7, none,
  some w112, none, some w1016, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w7879, some w275, some w837,
  some w4001, some w41, none, none, some w17, some w399, some w15, none, some w289, none, some w4174, none,
  none, none, none, none, none, some w26935, some w3281, some w3284, some w16, some w465, none, none,
  none, none, some w581, some w4148, some w3663, some w3534, some w7395, none, none, none, none, none,
  none, some w720, some w21, none, some w583, none, none, none, none, none, none, none,
  some w763, some w471, some w756, some w1069, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w12561, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3811
]
private def group25_pathWords63 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 445225714225, 0, 591218950705, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 445225714195, 0,
  591218950675, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 654285877540, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27826607137, 31768290081, 36951184417,
  40892867361, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 31768290066,
  0, 40892867346, 0, 0, 0, 0, 0, 0, 27825357331,
  32908853779, 37168169491, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27254206756, 31768326436, 35810586916, 40892867364, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36409779286, 40973182038, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2238161697, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911832
]⟩

private def group25_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨31095732060695, group25_pathWords63, 3, [0, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group25_pathWords63.checked 31095732060695 = true from checked_of_cells (cells := group25_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch40 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group25_seed0, group25_seed1, group25_seed2, group25_seed3, group25_seed4, group25_seed5, group25_seed6, group25_seed7, group25_seed8, group25_seed9, group25_seed10, group25_seed11, group25_seed12, group25_seed13, group25_seed14, group25_seed15, group25_seed16, group25_seed17, group25_seed18, group25_seed19, group25_seed20, group25_seed21, group25_seed22, group25_seed23, group25_seed24, group25_seed25, group25_seed26, group25_seed27, group25_seed28, group25_seed29, group25_seed30, group25_seed31, group25_seed32, group25_seed33, group25_seed34, group25_seed35, group25_seed36, group25_seed37, group25_seed38, group25_seed39, group25_seed40, group25_seed41, group25_seed42, group25_seed43, group25_seed44, group25_seed45, group25_seed46, group25_seed47, group25_seed48, group25_seed49, group25_seed50, group25_seed51, group25_seed52, group25_seed53, group25_seed54, group25_seed55, group25_seed56, group25_seed57, group25_seed58, group25_seed59, group25_seed60, group25_seed61, group25_seed62, group25_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group26_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2178, some w5069, some w147, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w30214,
  none, none, none, some w28, some w184, some w0, none, none, none, none, some w7, none,
  none, some w1857, some w4651, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w15003, some w820, some w837,
  some w959, some w41, none, none, some w17, some w399, some w15, none, none, none, none, none,
  none, none, none, some w134, some w26492, some w4147, some w10171, some w3284, some w16, some w465, none, none,
  none, none, some w581, some w22, none, some w5271, some w6488, some w474, none, none, none, none,
  none, some w720, some w21, some w6133, some w583, some w588, none, none, none, none, none, none,
  some w763, some w471, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6064, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24540
]
private def group26_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434908985905, 508218149425, 591218950705, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298091844115, 0, 0, 0,
  591218950675, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 588967999060, 627395032660, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27181812273, 31763634737, 36951184417,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 23213937171, 27181811619,
  31763634339, 37168169491, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 36813043284, 39252948564, 43798525524, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 36810499941, 40930316869, 43774478181, 0, 0, 0,
  0, 0, 0, 32383247446, 36409779286, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2323010593, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2454022056
]⟩

private def group26_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨31096235377175, group26_pathWords0, 3, [0, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group26_pathWords0.checked 31096235377175 = true from checked_of_cells (cells := group26_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, none, none, some w76, some w765, some w13, none, none,
  none, some w2, none, none, none, some w75, some w764, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w525, none,
  none, none, none, none, none, none, none, some w81, some w1329, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1897, some w2438, some w372, some w14, none, none, some w18784,
  some w80, some w1346, none, none, some w183, some w399, some w15, none, none, some w18783, some w85, some w1367,
  none, none, none, some w1642, some w111, none, none, none, none, none, none, none,
  none, none, some w2210, some w168, none, none, none, none, none, none, none, none,
  none, some w2496, some w169, none, some w1767, none, none, none, none, none, none, none,
  some w2540, some w1674, some w2342, none, none, none, none, none, none, none, none, some w2678,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, some w4530, none, none,
  none, none, none, some w250, some w2163, none, none, none, none, none, none, none,
  none, some w1021, some w3810, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1868
]
private def group26_pathWords1 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 0, 0, 591218950945, 663696524065,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 591218950930,
  663696524050, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 655554200935, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11416261681, 14049315361, 18630615841, 23211909921, 0, 0, 37168169761,
  40926266145, 45221233441, 0, 0, 14049315234, 18630615826, 23211909906, 0, 0,
  37168169746, 40926266130, 45221233426, 0, 0, 0, 18630615571, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211942196,
  27793170740, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793691461, 32373871429, 0, 40930251589, 0, 0, 0, 0,
  0, 0, 0, 32382202966, 36408734806, 40972137558, 0, 0, 0,
  0, 0, 0, 0, 0, 37078910311, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 712397873, 0, 0, 0, 0, 0,
  2271560481, 2557891633, 0, 0, 0, 0, 0, 0, 0,
  0, 2271560466, 2557891634, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587121272
]⟩

private def group26_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨31233137459751, group26_pathWords1, 3, [0, 1, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group26_pathWords1.checked 31233137459751 = true from checked_of_cells (cells := group26_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, none, some w147, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, some w28, some w184, some w0, none, none, none, none, some w7, none,
  none, none, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w987, some w1466, some w837,
  some w353, some w41, none, none, some w17, some w399, some w15, none, none, none, some w363, none,
  none, none, none, none, none, some w2887, some w424, some w3284, some w16, some w465, none, none,
  none, none, some w581, some w22, none, some w502, some w1325, none, none, none, none, none,
  none, some w720, some w21, none, some w583, none, none, none, none, none, none, none,
  some w763, some w471, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612
]
private def group26_pathWords2 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 0, 591218950705, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  591218950675, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27793183777, 32374080049, 36951184417,
  40926290721, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 0,
  0, 40926290706, 0, 0, 0, 0, 0, 0, 27793900051,
  32374080019, 37168169491, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 36345360676, 40926290724, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36409779286, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830
]⟩

private def group26_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨32195210134039, group26_pathWords2, 3, [0, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group26_pathWords2.checked 32195210134039 = true from checked_of_cells (cells := group26_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, some w13351, none, none, some w11, none, none,
  none, some w2, none, none, some w1117, none, none, some w7025, none, none, none, some w5055,
  some w1252, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w6994, none, none, some w67, none, none, none, none, none, some w4, some w3561, none,
  none, some w1177, none, none, none, none, none, none, some w6556, none, none, none,
  none, none, none, none, none, none, none, some w7473, none, none, none, none,
  none, none, none, none, none, none, some w7496, none, none, none, none, none,
  none, none, none, none, none, some w7501, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w1310, some w14, some w1972, some w281, some w15231,
  some w79, some w141, none, none, some w17, some w51, some w15, some w373, some w10192, some w1693, some w10274, some w142,
  none, none, none, some w2741, some w7854, none, none, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w3985, some w9320, some w162, some w1506, none, none, none, none,
  none, some w146, some w8519, some w4794, some w1709, some w4387, none, none, none, none, none, none,
  some w27397, some w9319, none, none, none, none, none, none, none, none, none, some w28101,
  some w10297, none, none, none, none, none, none, none, none, none, some w28763, some w10332,
  none, none, none, none, none, none, none, none, none, some w29302, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2655, none,
  some w1410, none, none, none, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w11060, none, none, none,
  none, some w2115, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7839
]
private def group26_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 517983257185, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  0, 728120767810, 0, 0, 0, 296913176995, 361337686435, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517983265060, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 517983003205, 0, 0, 728120767045, 0, 0, 0, 0,
  0, 0, 517983257110, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591150719335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662318487160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701491144585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 17825307185, 23211909921, 27793175841, 32373953569, 36946920033,
  40926265905, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32373954066,
  36946666818, 40926000450, 45507564306, 0, 0, 0, 17740302755, 22035270051, 0,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373937700, 36946927908, 40926261540, 45507547940, 0, 0, 0, 0,
  0, 27793174821, 32373937701, 36946666053, 40925999685, 45507547941, 0, 0, 0,
  0, 0, 0, 32373953046, 36946919958, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946911591, 41394905447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41394771576, 43843196536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43841054601, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983070241, 0, 1450744369, 0, 0,
  0, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1382517155,
  0, 0, 0, 0, 2844221971, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844221733
]⟩

private def group26_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901558976407, group26_pathWords3, 3, [0, 2, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group26_pathWords3.checked 17901558976407 = true from checked_of_cells (cells := group26_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w65, some w3862, some w3, none, some w529, some w13352, none, none, some w3333, none, none,
  some w26, some w2, some w698, some w600, some w422, none, none, some w50, none, none, none, some w1360,
  some w609, none, none, none, none, some w3890, none, none, none, none, some w27, some w6985,
  some w2692, none, none, some w580, none, none, none, none, none, some w31, some w2835, none,
  none, some w374, none, none, none, none, none, none, some w4642, none, none, none,
  none, none, none, none, none, none, none, some w5081, none, none, none, none,
  none, none, none, none, none, none, some w5085, none, none, none, none, none,
  none, none, none, none, none, some w5091, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w4576, some w1673, some w15233,
  some w6150, some w1037, none, none, some w436, some w51, some w15, some w3274, some w3836, some w607, some w124, some w88,
  none, none, none, some w1173, some w2073, none, none, none, some w4368, some w176, none, none,
  none, none, some w201, some w82, some w3401, some w3996, some w1116, some w546, none, none, none, none,
  none, some w400, some w11387, some w3540, some w564, some w2766, none, none, none, none, none, none,
  some w9274, some w5837, none, none, none, none, none, none, none, none, none, some w9313,
  some w7407, none, none, none, none, none, none, none, none, none, some w9352, some w6513,
  none, none, none, none, none, none, none, none, none, some w9377, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, none,
  none, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6086
]
private def group26_pathWords4 : PathTable 10 := ⟨#[
  0, 153168078145, 251665982785, 298089816865, 0, 444690801985, 517983315265, 0, 0,
  728120894785, 0, 0, 251665994770, 298089816850, 361107130210, 444690797650, 517983327250, 0,
  0, 728121033010, 0, 0, 0, 296661518755, 361086028195, 0, 0,
  0, 0, 728120841235, 0, 0, 0, 0, 371390558740, 444690801940,
  517983326740, 0, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 517983314245, 0, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517982995750, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146537575, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662251579000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420614025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27793175121, 32373957921, 36946978113,
  40926127425, 45507564081, 0, 0, 15729124626, 18630613554, 23211909906, 27793174866, 32373957906,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 17488644515, 21783611811, 0,
  0, 0, 40926073875, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 32373957140, 36946989588, 40926257940, 45507555860, 0, 0, 0, 0,
  0, 27793175061, 32373957141, 36946977093, 40926126405, 45507555861, 0, 0, 0,
  0, 0, 0, 32373937446, 36946658598, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946661991, 41390723687, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390777976, 43776288376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43777157001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 0,
  0, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844221973
]⟩

private def group26_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901558979279, group26_pathWords4, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group26_pathWords4.checked 17901558979279 = true from checked_of_cells (cells := group26_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w2905, none, some w3, none, none, some w634, none, none, some w3205, none, none,
  some w26, some w2, some w698, some w477, some w422, none, none, some w2472, none, none, none, some w1360,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, some w344,
  some w2909, none, none, some w397, none, none, none, none, none, some w31, some w2835, none,
  none, some w374, none, none, none, none, none, none, some w2772, none, none, none,
  none, none, none, none, none, none, none, some w2915, none, none, none, none,
  none, none, none, none, none, none, some w2922, none, none, none, none, none,
  none, none, none, none, none, some w2925, none, none, none, none, none, none,
  none, none, none, none, none, some w10103, some w130, some w139, some w14, some w2252, some w2751, some w1067,
  some w4603, some w141, none, none, some w436, some w51, some w15, some w3658, some w851, some w607, some w3410, some w142,
  none, none, none, some w1173, some w2073, none, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, some w3401, some w4165, some w684, some w546, none, none, none, none,
  none, some w400, some w11387, some w3540, some w564, some w2766, none, none, none, none, none, none,
  some w10191, some w3843, none, none, none, none, none, none, none, none, none, some w10239,
  some w4817, none, none, none, none, none, none, none, none, none, some w10295, some w3685,
  none, none, none, none, none, none, none, none, none, some w10331, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, some w312,
  some w11114, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5212, some w6851, none, none, none, none, none,
  none, none, none, none, some w2326
]
private def group26_pathWords5 : PathTable 10 := ⟨#[
  0, 165232129345, 0, 298089816865, 0, 0, 517983069505, 0, 0,
  728120833345, 0, 0, 251665994770, 298089816850, 361107130210, 444690813970, 517983327250, 0,
  0, 728120906770, 0, 0, 0, 296661518755, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  517983265300, 0, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 517983314245, 0, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983256870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591150715495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662318425720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701490161545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10327008081, 15729124673, 18630613553, 23211909921, 27793175873, 32373954081, 36946732353,
  40926065985, 45507564321, 0, 0, 15729124626, 18630613554, 23211909906, 27793175826, 32373953554,
  36946990098, 40926139410, 45507564306, 0, 0, 0, 17488644515, 21783611811, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373957140, 36946928148, 40926261780, 45507555860, 0, 0, 0, 0,
  0, 27793175061, 32373957141, 36946977093, 40926126405, 45507555861, 0, 0, 0,
  0, 0, 0, 32373952806, 36946919718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946907751, 41394901607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41394710136, 43843135096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43840071561, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 1737073426,
  2023372050, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073429, 2023371285, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371046
]⟩

private def group26_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901558979407, group26_pathWords5, 3, [1, 4, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group26_pathWords5.checked 17901558979407 = true from checked_of_cells (cells := group26_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w182, none, some w499, none, some w11, none, none,
  some w26, some w2, some w285, some w661, none, some w549, none, some w50, none, none, none, some w1026,
  none, some w458, none, none, none, some w0, none, none, none, none, some w27, some w6191,
  none, some w3311, none, some w667, none, none, none, none, none, some w10402, none, some w4414,
  none, none, none, none, none, none, none, none, some w11699, some w5619, none, some w506,
  none, none, none, none, none, none, none, some w11720, none, none, none, none,
  none, none, none, none, none, none, some w11748, none, none, none, none, none,
  none, none, none, none, none, some w11762, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w130, some w139, some w14, some w1249, some w1690, some w4359,
  some w79, some w41, none, none, some w436, some w51, some w15, some w1035, some w1413, some w3842, some w124, some w88,
  none, none, none, some w2742, some w767, some w2885, none, none, some w16, some w93, none, none,
  none, none, some w201, some w82, some w895, some w407, some w6502, some w1131, none, none, none, none,
  none, some w400, some w11382, some w284, some w7405, some w929, none, none, none, none, none, none,
  some w479, some w13034, some w774, some w2903, none, none, none, none, none, none, none, some w6138,
  some w13129, none, none, none, none, none, none, none, none, none, some w6500, some w13179,
  none, none, none, none, none, none, none, none, none, some w6514, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, some w312,
  none, some w894, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5212, none, some w24449, none, none, none, none,
  none, none, none, none, none, some w6407
]
private def group26_pathWords6 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 434906896945, 0, 591147787585, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 444690797890, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 283826948515, 0, 434884807075, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 434121574180,
  0, 591147787540, 0, 728121021220, 0, 0, 0, 0, 0,
  444690801685, 0, 591146526565, 0, 0, 0, 0, 0, 0,
  0, 0, 517983060310, 591146599030, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147570535, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662268106360, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700685051785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 15729124673, 18630613553, 23211909921, 27793175105, 32373941329, 36946736721,
  40926265905, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 27793174850, 32373937474,
  36946663026, 40926265650, 45507564562, 0, 0, 0, 18541414819, 22567946659, 27131349411,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373940564, 36946736724, 41391973652, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373941269, 36946650981, 41390712677, 45507293509, 0, 0, 0,
  0, 0, 0, 32373940566, 36946723158, 40921928790, 45507293526, 0, 0,
  0, 0, 0, 0, 0, 36946662439, 41391756647, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390785144, 43792815736,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43777271689, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 1737073426,
  0, 2271559986, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073429, 0, 2309170197, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309169494
]⟩

private def group26_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559038559, group26_pathWords6, 3, [1, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 46
  validPaths := (show group26_pathWords6.checked 17901559038559 = true from checked_of_cells (cells := group26_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w182, none, some w499, none, some w11, none, none,
  some w26, some w2, some w285, some w600, none, some w549, none, some w50, none, none, none, some w476,
  none, some w458, none, none, none, some w0, none, none, none, none, some w27, some w4404,
  none, some w97, none, some w580, none, none, none, none, none, some w2997, none, some w4414,
  none, none, none, none, none, none, none, none, some w3307, some w4647, none, some w506,
  none, none, none, none, none, none, none, some w3309, none, none, none, none,
  none, none, none, none, none, none, some w3321, none, none, none, none, none,
  none, none, none, none, none, some w3326, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w2533, some w14, some w2493, some w1572, none,
  some w79, some w41, none, none, some w17, some w51, some w15, some w1035, some w1270, none, some w124, some w88,
  none, none, none, some w522, some w767, some w277, none, none, some w16, some w176, none, none,
  none, none, some w5802, some w82, some w352, some w407, some w1116, some w920, none, none, none, none,
  none, some w146, some w5261, some w284, some w7405, some w929, none, none, none, none, none, none,
  some w159, some w5836, some w774, some w943, none, none, none, none, none, none, none, some w5557,
  some w6499, none, none, none, none, none, none, none, none, none, some w6154, some w6956,
  none, none, none, none, none, none, none, none, none, some w6957, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4114, none, none, some w312,
  none, none, none, some w1760, none, none, none, none, none, some w11081, none, none,
  none, some w11236, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2206
]
private def group26_pathWords7 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 434906896945, 0, 591147787585, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 444690797650, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 434884807075, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 434455028500,
  0, 591146415700, 0, 728121025300, 0, 0, 0, 0, 0,
  444690797605, 0, 591146526565, 0, 0, 0, 0, 0, 0,
  0, 0, 517982995030, 591146537590, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591146526055, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662251394680, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700417664905,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18563504689, 23211909921, 27153439281, 32373941569, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793174850, 32373937234,
  0, 40926265650, 45507564562, 0, 0, 0, 17807411619, 22567946659, 27181681059,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 22138168084,
  27793175060, 32373936724, 36946736724, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373937189, 36946650981, 41390712677, 45507293509, 0, 0, 0,
  0, 0, 0, 32373936726, 36946657878, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946658599, 41390712167, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390723704, 43776104056,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776288649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070290, 0, 0, 1737073426,
  0, 0, 0, 2844222786, 0, 0, 0, 0, 0,
  1697089955, 0, 0, 0, 2844206099, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844206166
]⟩

private def group26_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559038623, group26_pathWords7, 3, [1, 2, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 42
  validPaths := (show group26_pathWords7.checked 17901559038623 = true from checked_of_cells (cells := group26_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, none, none, none,
  some w26, some w2, some w730, some w477, none, some w19693, none, some w50, none, none, none, some w1952,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, some w2831,
  some w401, some w2774, none, some w397, none, none, none, none, none, some w31, none, some w3436,
  none, none, none, none, none, none, none, none, some w34, some w3877, none, some w19976,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3522, some w130, some w1443, some w14, some w1688, none, some w1575,
  some w1299, some w141, none, none, some w436, some w1540, some w15, some w3658, some w851, some w28100, some w124, some w142,
  none, none, none, some w2742, some w767, some w2885, none, none, some w123, some w93, none, none,
  none, none, some w3652, some w82, some w9277, some w5276, some w684, some w1276, none, none, none, none,
  none, some w400, some w86, some w18734, some w5851, some w4186, none, none, none, none, none, none,
  some w7894, some w90, some w18875, some w30030, none, none, none, none, none, none, none, some w3539,
  some w113, none, none, none, none, none, none, none, none, none, some w3851, some w114,
  none, none, none, none, none, none, none, none, none, some w4383, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2202, none, none, some w312,
  none, none, none, some w1641, none, none, none, none, none, some w12508, none, none,
  none, some w2166, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7837
]
private def group26_pathWords8 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 444690813970, 0, 591150716530,
  0, 728121033010, 0, 0, 0, 297982724515, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 434774766100,
  517983049300, 591150871060, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 591147786565, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591150715510, 0, 728116712470, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10613306689, 15729124673, 18583488289, 23211909921, 27173422881, 0, 36946929441,
  41391973697, 45507564321, 0, 0, 15729124626, 17556871730, 23211909906, 27793175826, 32373953554,
  36946908786, 40926265650, 45507564306, 0, 0, 0, 18541414819, 22567946659, 27131349411,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 22457905684,
  27793175060, 32373954068, 36946736660, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36946736661, 41391972677, 45507547701, 0, 0, 0,
  0, 0, 0, 32373953558, 36946711638, 40921945110, 45507294486, 0, 0,
  0, 0, 0, 0, 0, 36946919719, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41394901624, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843135369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070226, 0, 0, 1737073426,
  0, 0, 0, 2844222738, 0, 0, 0, 0, 0,
  1629981091, 0, 0, 0, 2844222739, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205846
]⟩

private def group26_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559039823, group26_pathWords8, 3, [1, 2, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group26_pathWords8.checked 17901559039823 = true from checked_of_cells (cells := group26_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w100, some w431, some w721, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w97, none, some w67, none, none, none, none, none, some w4, none, none,
  none, some w154, none, none, none, none, none, none, some w5, none, none, some w758,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1501, some w14, some w448, some w281, some w1286,
  some w80, some w141, none, none, some w17, some w51, some w15, some w373, some w1387, some w1199, some w85, some w142,
  none, none, none, some w1967, some w319, some w277, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1620, some w1585, some w162, some w365, none, none, none, none,
  none, some w87, some w21, some w284, some w1182, some w919, none, none, none, none, none, none,
  some w1283, some w23, some w1175, some w1195, none, none, none, none, none, none, none, some w5838,
  some w35, none, none, none, none, none, none, none, none, none, some w7958, some w37,
  none, none, none, none, none, none, none, none, none, some w7978, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5765, some w149, none, none, none, some w2165, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w12509, none, none, none, some w5512, none, none,
  none, none, none, none, none, none, none, some w3055
]
private def group26_pathWords9 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690813985, 517983196705, 591149754145, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18162939425, 23211909921, 27793175585, 32373953569, 36946859553,
  40926266145, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32373949794,
  36946859634, 40926266130, 45507564306, 0, 0, 0, 18625300899, 22588918179, 27181681059,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373954084, 36946929444, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 40926057285, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 40921805910, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36946859559, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41393939064, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43827734409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1403619105, 1737073441, 0,
  0, 0, 2739234593, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1652070965, 0, 0, 0, 2844205365, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205910
]⟩

private def group26_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559040823, group26_pathWords9, 3, [0, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group26_pathWords9.checked 17901559040823 = true from checked_of_cells (cells := group26_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, none, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, some w97, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w1443, some w14, some w1972, some w281, some w1575,
  some w79, some w141, none, none, some w17, some w51, some w15, some w373, none, none, none, some w142,
  none, none, none, some w1967, some w319, some w277, none, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w1620, some w1585, some w162, some w365, none, none, none, none,
  none, some w146, some w21, some w284, none, some w919, none, none, none, none, none, none,
  some w1283, some w23, none, some w1195, none, none, none, none, none, none, none, some w1468,
  some w35, none, none, none, none, none, none, none, none, none, some w1711, some w37,
  none, none, none, none, none, none, none, none, none, some w1874, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2656,
  some w5765, some w149, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w11061, some w472, none, none, none, none,
  none, none, none, none, none, some w1787
]
private def group26_pathWords10 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 0, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 591146415700, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18583488289, 23211909921, 27793175841, 32373953569, 36946929441,
  40926265905, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 0,
  0, 0, 45507564306, 0, 0, 0, 18625300899, 22588918179, 27181681059,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373954084, 36946929444, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946650981, 0, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 0, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41394906744, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843217289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1115200049, 1403619105, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1403619108, 1737073444, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073445
]⟩

private def group26_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559040919, group26_pathWords10, 3, [0, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group26_pathWords10.checked 17901559040919 = true from checked_of_cells (cells := group26_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w182, some w1558, none, none, some w11, none, none,
  none, some w2, none, none, some w1117, none, none, none, none, none, none, some w1952,
  some w1252, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w7463, some w15648, none, some w8761, none, none, none, none, none, some w4, some w3561, some w5082,
  none, some w1177, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w4202, none, none, none, none,
  none, none, none, none, none, none, some w4430, none, none, none, none, none,
  none, none, none, none, none, some w4434, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w2533, some w14, some w2493, some w11384, some w2123,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w9276, some w1693, none, none,
  none, none, none, some w1967, some w6100, some w277, none, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w3985, some w11444, some w15298, some w1506, none, none, none, none,
  none, some w146, some w8519, some w15225, some w1709, some w4387, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w15223,
  some w5568, none, none, none, none, none, none, none, none, none, some w15325, some w5288,
  none, none, none, none, none, none, none, none, none, some w15387, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2655, none,
  some w12479, none, none, none, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w17296, none, none, none,
  none, some w2115, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7839
]
private def group26_pathWords11 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 517983061345, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  0, 0, 0, 0, 0, 297982724515, 361337686435, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517983003940, 591146676820, 0, 728120767060, 0, 0, 0, 0, 0,
  444690797125, 517983003205, 591146676805, 0, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146669095, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662253683320, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700454283145,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18563504689, 23211909921, 27153439281, 32373941601, 36946724193,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373937746,
  36946666818, 0, 0, 0, 0, 0, 18625300899, 23104817571, 27181681059,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373937700, 36946666788, 40925999700, 45507547940, 0, 0, 0, 0,
  0, 27793174821, 32373937701, 36946667301, 40925999685, 45507547941, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946666791, 41390855207, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390854776, 43778392696,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43778385801, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983070241, 0, 1383635505, 0, 0,
  0, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1411877283,
  0, 0, 0, 0, 2844221971, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844221733
]⟩

private def group26_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559041687, group26_pathWords11, 3, [0, 2, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group26_pathWords11.checked 17901559041687 = true from checked_of_cells (cells := group26_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w100, some w59, some w721, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w758,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1443, some w14, some w448, some w281, some w188,
  some w80, some w141, none, none, some w17, some w51, some w15, some w373, some w254, some w1199, some w85, some w142,
  none, none, none, none, none, some w277, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w1585, some w162, some w165, none, none, none, none,
  none, some w87, some w21, some w1553, some w160, some w475, none, none, none, none, none, none,
  some w96, some w23, some w1175, some w5878, none, none, none, none, none, none, none, some w1355,
  some w35, none, none, none, none, none, none, none, none, none, some w1449, some w37,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5765, some w149, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1614, none, none, none, some w5512, none, none,
  none, none, none, none, none, none, none, some w2329
]
private def group26_pathWords12 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690813985, 517983327265, 591149754145, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18583488289, 23211909921, 27793175585, 32373953569, 36946990113,
  40926266145, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32373957954,
  36946859634, 40926266130, 45507564306, 0, 0, 0, 0, 0, 27181681059,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946929444, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946997829, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40921805910, 45507298614, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861157769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1403619105, 1737073441, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073477, 0, 0, 0, 2844205365, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205366
]⟩

private def group26_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559042871, group26_pathWords12, 3, [0, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group26_pathWords12.checked 17901559042871 = true from checked_of_cells (cells := group26_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w2305, none, some w3, none, none, none, some w499, none, some w2707, none, none,
  some w26, some w2, none, some w477, some w422, some w549, none, some w2472, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, some w2831,
  none, some w2774, none, some w397, none, none, none, none, none, some w31, none, some w2264,
  none, some w374, none, none, none, none, none, none, some w34, some w3877, none, some w11782,
  none, none, none, none, none, none, none, some w2094, none, none, none, none,
  none, none, none, none, none, none, some w2268, none, none, none, none, none,
  none, none, none, none, none, some w2269, none, none, none, none, none, none,
  none, none, none, none, none, some w3522, some w130, some w1443, some w14, some w1688, some w1503, some w1575,
  some w5028, some w141, none, none, some w436, some w51, some w15, some w3658, some w851, some w607, some w3410, some w142,
  none, none, none, some w2742, some w767, some w2885, none, none, some w123, some w93, none, none,
  none, none, some w3652, some w82, some w10193, some w3163, some w684, some w546, none, none, none, none,
  none, some w400, some w86, some w10244, some w564, some w2766, none, none, none, none, none, none,
  some w479, some w90, some w18874, some w30027, none, none, none, none, none, none, none, some w3539,
  some w4373, none, none, none, none, none, none, none, none, none, some w3851, some w3173,
  none, none, none, none, none, none, none, none, none, some w4383, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  some w11114, some w7791, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w6850, some w24253, none, none, none, none, none, none,
  none, none, none, some w24453
]
private def group26_pathWords13 : PathTable 10 := ⟨#[
  0, 169812911425, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  728116716865, 0, 0, 251665994770, 298089816850, 0, 444690813970, 517983327250, 591146538610,
  0, 728120906770, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 434774766100,
  0, 591150871060, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 591151964485, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 591150715510, 0, 728116577590, 0, 0, 0,
  0, 0, 0, 0, 591151841575, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662336443000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701778438025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10613306689, 15729124673, 18583488289, 23211909921, 27173422881, 32373957953, 36946929441,
  40921949505, 45507564321, 0, 0, 15729124626, 18630613554, 23211909906, 27793175826, 32373953554,
  36946990098, 40926139410, 45507564306, 0, 0, 0, 18541414819, 22567946659, 27131349411,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 22457905684,
  27793175060, 32373957908, 36946997780, 40926261780, 45507555860, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36946997781, 40926126405, 45507555861, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 40921810230, 45507286326, 0, 0,
  0, 0, 0, 0, 0, 36946919719, 41396027687, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41394901624, 43861152376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843135369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  2023372050, 2271433746, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371094, 2267104566, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309181735
]⟩

private def group26_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559042895, group26_pathWords13, 3, [1, 5, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group26_pathWords13.checked 17901559042895 = true from checked_of_cells (cells := group26_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w182, some w59, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, some w97, none, some w801, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w2533, some w14, some w2493, some w1673, some w188,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w254, none, none, none,
  none, none, none, some w1967, some w319, some w277, none, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w1541, some w9324, some w2214, some w165, none, none, none, none,
  none, some w146, some w21, some w1553, some w160, some w897, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w1355,
  some w35, none, none, none, none, none, none, none, none, none, some w1449, some w37,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2656,
  none, some w149, some w6400, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, some w515, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2326
]
private def group26_pathWords14 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 517983327265, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 591146415700, 0, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18563504689, 23211909921, 27153439281, 32373957921, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  0, 0, 0, 0, 0, 0, 18625300899, 22588918179, 27181681059,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373957924, 36946997844, 40926122580, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946997829, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861157769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1115200049, 0, 1737073441, 2023372321,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371046
]⟩

private def group26_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559044759, group26_pathWords14, 3, [0, 3, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group26_pathWords14.checked 17901559044759 = true from checked_of_cells (cells := group26_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, some w59, none, none, some w542, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w97, none, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1443, some w14, some w1688, some w281, some w188,
  some w1448, some w141, none, none, some w17, some w51, some w15, some w373, some w254, none, none, some w142,
  none, none, none, some w1967, some w319, some w277, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1620, some w1585, some w162, some w165, none, none, none, none,
  none, some w87, some w21, some w1553, some w160, some w919, none, none, none, none, none, none,
  some w1283, some w23, none, some w5878, none, none, none, none, none, none, none, some w1355,
  some w35, none, none, none, none, none, none, none, none, none, some w1449, some w37,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2656,
  some w5765, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w11061, none, none, none, none, some w1051,
  none, none, none, none, none, none, none, none, none, some w5512
]
private def group26_pathWords15 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 517983327265, 0, 0,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18583488289, 23211909921, 27173422881, 32373953569, 36946990113,
  40926139425, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32373957954,
  0, 0, 45507564306, 0, 0, 0, 18625300899, 22588918179, 27181681059,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373954084, 36946929444, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946997829, 40926122565, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 0, 45507298614, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861157769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1115200049, 1403619105, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1403619108, 0, 0, 0, 0, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844205365
]⟩

private def group26_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559044887, group26_pathWords15, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group26_pathWords15.checked 17901559044887 = true from checked_of_cells (cells := group26_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w182, some w1558, none, none, some w11, none, none,
  none, some w2, some w136, none, some w1117, none, none, none, none, none, none, some w1952,
  some w19382, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w401, some w97, none, some w2570, none, none, none, none, none, some w4, some w3561, some w5082,
  none, some w1177, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w4202, none, none, none, none,
  none, none, none, none, none, none, some w4430, none, none, none, none, none,
  none, none, none, none, none, some w4434, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w4144, some w11383, some w2123,
  some w79, some w41, none, none, some w17, some w359, some w15, none, some w9275, some w1693, none, none,
  none, none, none, some w12799, some w6100, some w277, none, none, some w16, some w445, none, none,
  none, none, some w73, some w22, some w3985, some w7376, some w3544, some w1506, none, none, none, none,
  none, some w87, some w21, some w4794, some w1709, some w1676, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w18727,
  some w5568, none, none, none, none, none, none, none, none, none, some w18949, some w5288,
  none, none, none, none, none, none, none, none, none, some w19079, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2655, none,
  some w1410, none, none, none, none, some w1843, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w17296, none, none, none,
  none, some w2115, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1896
]
private def group26_pathWords16 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 434906896945, 517983061345, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 517983003970, 0,
  0, 0, 0, 0, 0, 297982724515, 362407233955, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 591146415700, 0, 728116696660, 0, 0, 0, 0, 0,
  444690797125, 517983003205, 591146676805, 0, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146669095, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662253683320, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700454283145,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 26885003825, 32373941345, 36946724193,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 32373937730,
  36946666818, 0, 0, 0, 0, 0, 18809850275, 23104817571, 27181681059,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 32373937700, 36946667300, 40921929300, 45507547940, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946666053, 40925999685, 45507547717, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946666535, 41390855207, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390850680, 43778392696,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43778320265, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983070241, 0, 1450744369, 0, 0,
  0, 0, 2844222497, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1411877283,
  0, 0, 0, 0, 2844221971, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222021
]⟩

private def group26_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559049751, group26_pathWords16, 3, [0, 2, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group26_pathWords16.checked 17901559049751 = true from checked_of_cells (cells := group26_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w182, some w59, some w499, none, some w11, none, none,
  some w26, some w2, some w136, some w636, some w422, some w549, none, some w50, none, none, none, none,
  some w4397, some w458, none, none, none, some w0, none, none, none, none, some w27, none,
  none, some w97, none, some w790, none, none, none, none, none, some w31, some w833, some w2264,
  none, some w374, none, none, none, none, none, none, some w34, none, none, some w506,
  none, none, none, none, none, none, none, some w2094, none, none, none, none,
  none, none, none, none, none, none, some w2268, none, none, none, none, none,
  none, none, none, none, none, some w2269, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w4144, some w2211, some w188,
  some w79, some w41, none, none, some w1478, some w359, some w15, some w1035, some w7358, some w607, some w124, some w88,
  none, none, none, none, some w767, some w6108, none, none, some w16, some w445, none, none,
  none, none, some w201, some w82, none, some w3163, some w1403, some w546, none, none, none, none,
  none, some w239, some w86, some w1553, some w564, some w929, none, none, none, none, none, none,
  some w1420, some w90, some w774, some w19310, none, none, none, none, none, none, none, some w15234,
  some w4373, none, none, none, none, none, none, none, none, none, some w15338, some w3173,
  none, none, none, none, none, none, none, none, none, some w15399, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w11050, none, none, some w312,
  none, none, none, some w806, none, none, none, none, none, some w17345, none, none,
  none, some w11236, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2329
]
private def group26_pathWords17 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 434906896945, 517983327265, 591147787585, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 362514326290, 434886056050, 517983327250, 591146538610,
  0, 728121033010, 0, 0, 0, 0, 370460297635, 434884807075, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 728116573780, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 591151964485, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591151841575, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662336443000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701778438025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 26885003825, 32373957665, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124370, 18916942610, 23211909906, 27793174850, 32373957650,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 0, 22567946659, 26862913955,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36946997780, 40921806420, 45507555860, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946997829, 40926126405, 45507293509, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711638, 40921928790, 45507297590, 0, 0,
  0, 0, 0, 0, 0, 36946985255, 41396027687, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41395950200, 43861152376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43859912585, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070274, 0, 0, 1737073426,
  0, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  1680312739, 0, 0, 0, 2844206099, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205366
]⟩

private def group26_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559050783, group26_pathWords17, 3, [1, 2, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group26_pathWords17.checked 17901559050783 = true from checked_of_cells (cells := group26_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w797, some w59, some w721, none, some w13, none, none,
  none, some w2, some w136, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w790, none, none, none, none, none, some w4, some w211, some w1176,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w758,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w448, some w2211, some w188,
  some w80, some w1275, none, none, some w17, some w359, some w15, some w1550, some w254, some w1199, some w85, some w1349,
  none, none, none, none, some w3388, some w277, none, none, some w16, some w445, none, none,
  none, none, some w73, some w22, none, some w407, some w1403, some w165, none, none, none, none,
  none, some w87, some w21, some w1553, some w160, some w475, none, none, none, none, none, none,
  some w321, some w23, some w1175, some w7995, none, none, none, none, none, none, none, some w1355,
  some w35, none, none, none, none, none, none, none, none, none, some w1449, some w37,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1410, some w149, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1614
]
private def group26_pathWords18 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 434926880545, 517983327265, 591149754145, 0,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146415685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27793175585, 32373957665, 36946990113,
  40926266145, 45507560225, 0, 0, 15729124674, 18916942610, 23211909906, 27182930034, 32373957954,
  36946859634, 40926266130, 45507560210, 0, 0, 0, 0, 23155149219, 27181681059,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946736724, 40921806420, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946997829, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 40921805910, 45507285830, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861157769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450744369, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073477
]⟩

private def group26_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559050807, group26_pathWords18, 3, [0, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group26_pathWords18.checked 17901559050807 = true from checked_of_cells (cells := group26_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w137, some w19451, none, some w13390, none, some w2624, none, none,
  some w26, some w2, some w136, some w477, some w9442, some w549, none, some w2623, none, none, none, none,
  some w4397, some w458, none, none, none, some w56, none, none, none, none, some w27, some w2831,
  none, some w2774, none, some w397, none, none, none, none, none, some w19450, some w833, some w1176,
  none, some w11788, none, none, none, none, none, none, some w34, some w3877, none, some w13496,
  none, none, none, none, none, none, none, some w19694, none, none, none, none,
  none, none, none, none, none, none, some w19813, none, none, none, none, none,
  none, none, none, none, none, some w19880, none, none, none, none, none, none,
  none, none, none, none, none, some w3522, some w130, some w340, some w14, some w1688, some w18503, some w1575,
  some w5032, some w141, none, none, some w1478, some w359, some w15, some w6455, some w851, some w18737, some w4807, some w142,
  none, none, none, none, some w767, some w6108, none, none, some w123, some w93, none, none,
  none, none, some w3652, some w82, none, some w407, some w684, some w1276, none, none, none, none,
  none, some w239, some w86, some w2677, some w15301, some w19326, none, none, none, none, none, none,
  some w1420, some w90, some w15292, some w5051, none, none, none, none, none, none, none, some w3539,
  some w18972, none, none, none, none, none, none, none, none, none, some w3851, some w19110,
  none, none, none, none, none, none, none, none, none, some w4383, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3257, none, some w312,
  none, none, none, some w2964, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1569, none, none, none, some w6075,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7836
]
private def group26_pathWords19 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 362514326305, 430900348705, 0, 591150737185, 0,
  728120972065, 0, 0, 251665994770, 298089816850, 362514326290, 444690813970, 517983265810, 591146538610,
  0, 728120972050, 0, 0, 0, 0, 370460297635, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 434774766100,
  0, 591150871060, 0, 728121029140, 0, 0, 0, 0, 0,
  429806623285, 517983048805, 591146415685, 0, 728120955445, 0, 0, 0, 0,
  0, 0, 517983048790, 591150715510, 0, 728116573510, 0, 0, 0,
  0, 0, 0, 0, 591150858535, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662320714360, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701526779785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10613306689, 15729124673, 18916942625, 23211909921, 27173422881, 32373954113, 36946929441,
  40926204705, 45507564321, 0, 0, 15729124370, 18916942610, 23211909906, 26864162930, 32373953554,
  36946928658, 40926204690, 45507564306, 0, 0, 0, 0, 22567946659, 26862913955,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 22457905684,
  27793175060, 0, 36946736724, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946736709, 40926188085, 45507559733, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711638, 40921806150, 45507293510, 0, 0,
  0, 0, 0, 0, 0, 36946919719, 41395044647, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41394901624, 43845423736,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843135369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1182308914, 0, 1737073426,
  0, 0, 0, 2844222482, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073428, 0, 0, 0, 2740351508, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205382
]⟩

private def group26_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559046927, group26_pathWords19, 3, [1, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group26_pathWords19.checked 17901559046927 = true from checked_of_cells (cells := group26_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w2305, none, some w3, some w137, none, none, some w499, none, some w2707, none, none,
  some w26, some w2, some w136, some w636, some w422, some w549, none, some w50, none, none, none, some w1952,
  some w4397, some w458, none, none, none, some w56, none, none, none, none, some w27, none,
  some w401, some w97, none, some w2570, none, none, none, none, none, some w31, some w5334, some w2264,
  none, some w374, none, none, none, none, none, none, some w34, none, none, some w506,
  none, none, none, none, none, none, none, some w2094, none, none, none, none,
  none, none, none, none, none, none, some w2268, none, none, none, none, none,
  none, none, none, none, none, some w2269, none, none, none, none, none, none,
  none, none, none, none, none, some w18000, some w130, some w340, some w14, none, some w1503, some w9317,
  some w5028, some w19308, none, none, some w1478, some w359, some w15, some w6455, some w7358, some w607, some w124, some w88,
  none, none, none, some w12799, some w767, some w6108, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, some w2291, some w3163, some w3544, some w546, none, none, none, none,
  none, some w239, some w86, some w8550, some w564, some w929, none, none, none, none, none, none,
  some w1420, some w90, some w774, some w5051, none, none, none, none, none, none, none, some w15234,
  some w4373, none, none, none, none, none, none, none, none, none, some w15338, some w3173,
  none, none, none, none, none, none, none, none, none, some w15399, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2202, none, none, some w312,
  none, none, none, some w806, none, none, none, none, none, some w12508, none, none,
  none, some w6087, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7837
]
private def group26_pathWords20 : PathTable 10 := ⟨#[
  0, 169812911425, 0, 298089816865, 362514326305, 0, 0, 591147787585, 0,
  728116716865, 0, 0, 251665994770, 298089816850, 362514326290, 434886056050, 517983327250, 591146538610,
  0, 728121033010, 0, 0, 0, 297982724515, 370460297635, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 591146415700, 0, 728116696660, 0, 0, 0, 0, 0,
  444690800965, 517983049285, 591151964485, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591151841575, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662336443000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701778438025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10613306945, 15729124673, 18916942625, 23211909921, 0, 32373957953, 36946736705,
  40921949505, 45507294785, 0, 0, 15729124370, 18916942610, 23211909906, 26864162930, 32373957650,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 18809850275, 22567946659, 26862913955,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373937748, 36946997780, 40921929300, 45507555860, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946712133, 40926126405, 45507293509, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711638, 40921928790, 45507293510, 0, 0,
  0, 0, 0, 0, 0, 36946985255, 41396027687, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41395950200, 43861152376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43859912585, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070226, 0, 0, 1737073426,
  0, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  1629981091, 0, 0, 0, 2844222483, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205846
]⟩

private def group26_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559051791, group26_pathWords20, 3, [1, 2, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group26_pathWords20.checked 17901559051791 = true from checked_of_cells (cells := group26_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w182, some w59, none, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w97, none, some w790, none, none, none, none, none, some w4, some w1244, some w1176,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w4144, some w2211, some w188,
  some w79, some w41, none, none, some w17, some w359, some w15, none, some w254, none, none, none,
  none, none, none, some w1967, some w3388, some w277, none, none, some w16, some w445, none, none,
  none, none, some w73, some w22, some w582, some w266, some w1403, some w165, none, none, none, none,
  none, some w87, some w21, some w1553, some w160, some w475, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w1355,
  some w35, none, none, none, none, none, none, none, none, none, some w1449, some w37,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1410, none, some w6400, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1139
]
private def group26_pathWords21 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 434906896945, 517983327265, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 0, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 517982987845, 591146415685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 26885003825, 32373957665, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 32373957954,
  0, 0, 0, 0, 0, 0, 18625300899, 23155149219, 27181681059,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 40921806420, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946997829, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861157769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450744369, 0, 2023372321,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333
]⟩

private def group26_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559052823, group26_pathWords21, 3, [0, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group26_pathWords21.checked 17901559052823 = true from checked_of_cells (cells := group26_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w1125, none, some w11, none, none,
  none, some w2, none, some w661, none, some w745, none, none, none, none, none, some w1026,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, some w13316,
  none, some w6207, none, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w2263, none, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w6887, some w139, some w14, none, some w1690, some w4359,
  some w79, some w41, none, none, some w436, some w5797, some w15, some w5530, some w1413, some w3842, some w1694, some w1132,
  none, none, none, some w2742, some w1741, some w2885, none, none, some w16, some w6531, none, none,
  none, none, some w14949, some w22, some w895, some w28087, some w1225, some w1131, none, none, none, none,
  none, some w400, some w21, some w3669, none, some w1241, none, none, none, none, none, none,
  some w479, some w28088, some w1200, some w2903, none, none, none, none, none, none, none, some w15230,
  some w35, none, none, none, none, none, none, none, none, none, some w15333, some w37,
  none, none, none, none, none, none, none, none, none, some w15396, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w11052, none, some w23818, none, none,
  none, some w2166, none, none, none, none, none, some w472, none, none, none, some w2740,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6084
]
private def group26_pathWords22 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 591147587185, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 591146739010,
  0, 0, 0, 0, 0, 283826948515, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 434186593060,
  0, 591146608420, 0, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146722390, 0, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 15729108049, 18630613553, 23211909921, 0, 32373941329, 36946736721,
  40926265905, 45507564577, 0, 0, 15729124626, 18546727474, 23211909906, 27136662066, 32373937474,
  36946663026, 41390925122, 45507563826, 0, 0, 0, 18541414819, 22583675299, 27131349411,
  0, 0, 40926265875, 45507298579, 0, 0, 0, 0, 21869732644,
  27793174820, 32373940564, 36946735444, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 36946670149, 0, 45507228229, 0, 0, 0,
  0, 0, 0, 32373940566, 36946735446, 40920884310, 45507293526, 0, 0,
  0, 0, 0, 0, 0, 36946724119, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391772024, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793061769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1108838819, 0,
  1696041379, 0, 0, 0, 2844222739, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844201764, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205398
]⟩

private def group26_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559071319, group26_pathWords22, 3, [2, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group26_pathWords22.checked 17901559071319 = true from checked_of_cells (cells := group26_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w100, none, some w1125, none, some w13, none, none,
  none, some w2, none, some w1982, none, some w1880, none, some w12, none, none, none, none,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, some w6981,
  none, some w7002, none, some w67, none, none, none, none, none, some w4, none, some w6208,
  none, none, none, none, none, none, none, none, some w5, some w10435, none, some w32974,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w10101, none, some w139, none, some w448, none, none,
  none, some w141, none, none, none, some w4563, none, some w4569, none, none, none, some w142,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w22, none, none, none, some w365, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5877, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12441, none, some w9963,
  none, some w149, none, none, none, some w2437, none, none, none, some w9092, none, some w312,
  none, none, none, some w6868, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w8442,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w8461
]
private def group26_pathWords23 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690813985, 0, 591147587185, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 434926880530, 0, 591149754130,
  0, 728121033490, 0, 0, 0, 0, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 434774765860,
  0, 591150870820, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 591149537125, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591150719350, 0, 728115594070, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9751402609, 0, 18630613553, 0, 27793175585, 0, 0,
  0, 45507564321, 0, 0, 0, 18583488274, 0, 27173422866, 0,
  0, 0, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793174820, 0, 0, 0, 45507564324, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507224406, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 607819889, 0, 1111136369, 0, 1737073441, 0,
  0, 0, 2844222769, 0, 0, 0, 1135183634, 0, 1737073426,
  0, 0, 0, 2739234578, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2740351268, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844201814
]⟩

private def group26_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559006007, group26_pathWords23, 2, [0, 1, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group26_pathWords23.checked 17901559006007 = true from checked_of_cells (cells := group26_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, some w499, none, none, none, none,
  some w26, some w2, none, some w477, none, some w549, none, some w50, none, none, none, some w476,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, some w3079,
  none, some w2774, none, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w10434, none, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w1443, some w14, some w1972, some w1572, some w1575,
  some w1299, some w141, none, none, some w10112, some w4563, some w15, some w4569, some w851, some w4796, some w124, some w142,
  none, none, none, some w6441, some w767, some w7319, none, none, some w123, some w176, none, none,
  none, none, some w3652, some w82, some w8524, some w28102, some w684, some w920, none, none, none, none,
  none, some w146, some w86, some w13037, none, some w929, none, none, none, none, none, none,
  some w159, some w15227, some w774, some w5597, none, none, none, none, none, none, none, some w10237,
  some w113, none, none, none, none, none, none, none, none, none, some w11518, some w114,
  none, none, none, none, none, none, none, none, none, some w11576, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4114, none, none, some w312,
  none, none, none, some w2207, none, none, none, none, none, some w11081, none, none,
  none, some w4558, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w10098
]
private def group26_pathWords24 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690813970, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690813460,
  0, 591150871060, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147766870, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18583488289, 23211909921, 27793175841, 32373941569, 36946929441,
  41391973697, 45507564321, 0, 0, 15729103954, 18583488274, 23211909906, 27173422866, 32373953554,
  36946929426, 40926265650, 45507564306, 0, 0, 0, 18557143459, 22567946659, 27147078051,
  0, 0, 40926265635, 45507564051, 0, 0, 0, 0, 22457905684,
  27793175060, 32373953044, 36946913044, 40926261780, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 36946735429, 0, 45507293509, 0, 0, 0,
  0, 0, 0, 32373936726, 36946670166, 40921928790, 45507228246, 0, 0,
  0, 0, 0, 0, 0, 36946727959, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391833464, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43794044809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070290, 0, 0, 1737073426,
  0, 0, 0, 2844222770, 0, 0, 0, 0, 0,
  1697089955, 0, 0, 0, 2844222755, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844201558
]⟩

private def group26_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559071631, group26_pathWords24, 3, [1, 2, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group26_pathWords24.checked 17901559071631 = true from checked_of_cells (cells := group26_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w1125, none, some w11, none, none,
  none, some w2, none, none, none, some w745, none, none, none, none, none, none,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, some w6981,
  none, some w7002, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w10435, none, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w1972, some w281, some w9315,
  some w79, some w141, none, none, some w17, some w4563, some w15, some w4569, none, some w4796, some w1694, some w142,
  none, none, none, some w6441, some w1741, some w7319, none, none, some w16, some w176, none, none,
  none, none, some w10124, some w22, some w352, some w1820, some w162, some w365, none, none, none, none,
  none, some w146, some w21, some w958, none, some w1241, none, none, none, none, none, none,
  some w159, some w23, some w1200, some w5597, none, none, none, none, none, none, none, some w10241,
  some w35, none, none, none, none, none, none, none, none, none, some w11524, some w37,
  none, none, none, none, none, none, none, none, none, some w11580, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9963,
  none, some w149, none, none, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w8442,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w10098
]
private def group26_pathWords25 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 591147587185, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 0, 0, 0, 0, 0, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 434774765860,
  0, 591150870820, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591150719350, 0, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27793175841, 32373953569, 36946728561,
  40926265905, 45507564321, 0, 0, 15729124674, 18583488274, 23211909906, 27173422866, 0,
  36946929426, 41390925122, 45507564306, 0, 0, 0, 18557143459, 22583675299, 27147078051,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 22457905444,
  27793174820, 32373936724, 36946671188, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946712421, 0, 45507228229, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40920884310, 45507228246, 0, 0,
  0, 0, 0, 0, 0, 36946919959, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41394905464, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843196809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1111136369, 0, 1737073441, 0,
  0, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2740351268, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844201558
]⟩

private def group26_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559006103, group26_pathWords25, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group26_pathWords25.checked 17901559006103 = true from checked_of_cells (cells := group26_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w797, some w431, some w721, none, some w13, none, none,
  none, some w2, none, some w1982, none, some w1880, none, some w12, none, none, none, some w4015,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w7470, none, some w2706, none, none, none, none, none, some w4, none, some w3085,
  none, some w154, none, none, none, none, none, none, some w5, some w2263, none, some w789,
  none, none, none, none, none, none, none, some w9463, none, none, none, none,
  none, none, none, none, none, none, some w13430, none, none, none, none, none,
  none, none, none, none, none, some w13460, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1501, some w14, some w448, none, some w1286,
  some w80, some w41, none, none, some w17, some w51, some w15, some w1550, some w1387, some w1199, some w85, some w204,
  none, none, none, some w1967, some w1741, some w277, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w4795, some w3409, some w1196, none, none, none, none,
  none, some w87, some w21, some w3669, some w6155, some w1241, none, none, none, none, none, none,
  some w96, some w23, some w1200, some w19305, none, none, none, none, none, none, none, some w5838,
  some w10294, none, none, none, none, none, none, none, none, none, some w7958, some w13186,
  none, none, none, none, none, none, none, none, none, some w7978, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1410, some w149, none, none, none, some w2165, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1614, none, none, none, some w7835, none, none,
  none, none, none, none, none, none, none, some w9190
]
private def group26_pathWords26 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434926880545, 517983196705, 591149754145, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 434926880530, 0, 591149754130,
  0, 728121033490, 0, 0, 0, 297998453155, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146722900, 0, 728115652180, 0, 0, 0, 0, 0,
  444690797125, 0, 591146738245, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517982987350, 591146722390, 0, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591149752855, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662303023480, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701243725705,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18162939425, 23211909921, 27793175585, 0, 36946859553,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27182930034, 32373949794,
  36946859634, 40926266130, 45507564594, 0, 0, 0, 18625300899, 22583675299, 27181681059,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946671140, 40920884820, 45507551540, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946670149, 41390924357, 45507228229, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40920884310, 45507228710, 0, 0,
  0, 0, 0, 0, 0, 36946859559, 41393938967, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41393939064, 43827732856,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43827734409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450744369, 1737073441, 0,
  0, 0, 2739234593, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073477, 0, 0, 0, 2844201541, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844201766
]⟩

private def group26_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559073335, group26_pathWords26, 3, [0, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group26_pathWords26.checked 17901559073335 = true from checked_of_cells (cells := group26_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w1370, none, some w1125, none, some w11, none, none,
  none, some w2, none, none, none, some w745, none, none, none, none, none, some w4015,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, some w7471, none, some w2706, none, none, none, none, none, some w4, none, some w3085,
  none, none, none, none, none, none, none, none, some w5, none, none, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w213, some w1310, none, some w8485, none, none,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6441, none, some w7319, none, none, none, some w176, none, none,
  none, none, none, some w22, none, none, none, some w8637, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5597, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2655, some w9963,
  none, some w149, none, none, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w11052, none, some w14537, none, none,
  none, some w2115, none, none, none, none, none, some w472, none, none, none, some w2740,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9190
]
private def group26_pathWords27 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434902833265, 0, 591147587185, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 0, 0, 0, 0, 297998453155, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 591146738980, 0, 728115652180, 0, 0, 0, 0, 0,
  444690797125, 0, 591146738245, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124641, 17825307185, 0, 27149375601, 0, 0,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 18557143459, 0, 27147078051,
  0, 0, 0, 45507564051, 0, 0, 0, 0, 0,
  27793174820, 0, 0, 0, 45507228244, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507228246, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983070241, 1111136369, 0, 1737073441, 0,
  0, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1108838819, 0,
  1645709731, 0, 0, 0, 2844221971, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844201764, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844201766
]⟩

private def group26_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559007895, group26_pathWords27, 2, [0, 2, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group26_pathWords27.checked 17901559007895 = true from checked_of_cells (cells := group26_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, none, some w31672, none, some w11, none, none,
  none, some w2, none, none, none, some w745, none, none, none, none, none, some w4015,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, some w6981,
  some w72, some w7002, none, some w67, none, none, none, none, none, some w4, none, some w3085,
  none, none, none, none, none, none, none, none, some w5, some w10435, none, some w32978,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w10101, none, some w1310, some w14, none, some w281, none,
  some w79, some w141, none, none, some w17, some w4563, some w15, some w4569, none, some w4796, some w1694, some w142,
  none, none, none, none, some w1741, none, none, none, some w16, some w92, none, none,
  none, none, some w10124, some w22, some w1620, some w4795, some w162, some w365, none, none, none, none,
  none, some w26612, some w21, some w958, some w6155, some w919, none, none, none, none, none, none,
  some w1283, some w23, some w28546, some w5877, none, none, none, none, none, none, none, some w10241,
  some w35, none, none, none, none, none, none, none, none, none, some w11524, some w37,
  none, none, none, none, none, none, none, none, none, some w11580, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, some w515, some w1476, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2326, some w24250, none, none, none, none, none, none,
  none, none, none, some w1230
]
private def group26_pathWords28 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 0, 591150720625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 0, 0, 0, 0, 297998453155, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 434774765860,
  517982987860, 591150870820, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146738245, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591150719350, 0, 728115663910, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9751402609, 0, 17825307185, 23211909921, 0, 32373953569, 0,
  40926265905, 45507564321, 0, 0, 15729124674, 18583488274, 23211909906, 27173422866, 0,
  36946929426, 41390925122, 45507564306, 0, 0, 0, 0, 22583675299, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 22457905444,
  27793174820, 32373954084, 36946671140, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 26331355701, 32373936709, 36946712421, 41390924357, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 40920896550, 45507224406, 0, 0,
  0, 0, 0, 0, 0, 36946919959, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41394905464, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843196809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 2023371044, 2271555876, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371046, 2266190886, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671
]⟩

private def group26_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559008023, group26_pathWords28, 3, [3, 5, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group26_pathWords28.checked 17901559008023 = true from checked_of_cells (cells := group26_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w797, some w59, some w721, none, some w13, none, none,
  none, some w2, none, some w1982, none, some w1880, none, some w12, none, none, none, none,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w311, none, some w790, none, none, none, none, none, some w4, none, some w3312,
  none, some w18, none, none, none, none, none, none, some w5, some w2263, none, some w789,
  none, none, none, none, none, none, none, some w3086, none, none, none, none,
  none, none, none, none, none, none, some w5087, none, none, none, none, none,
  none, none, none, none, none, some w5092, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w448, none, some w188,
  some w80, some w3073, none, none, some w17, some w51, some w15, some w1550, some w254, some w1199, some w85, some w204,
  none, none, none, none, some w1741, some w277, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w3844, some w1403, some w165, none, none, none, none,
  none, some w87, some w21, some w3669, some w160, some w1241, none, none, none, none, none, none,
  some w96, some w23, some w1200, some w19304, none, none, none, none, none, none, none, some w1355,
  some w4614, none, none, none, none, none, none, none, none, none, some w1449, some w6175,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1410, some w149, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1614, none, none, none, some w12674, none, none,
  none, none, none, none, none, none, none, some w2329
]
private def group26_pathWords29 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434926880545, 517983327265, 591149754145, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 434926880530, 0, 591149754130,
  0, 728121033490, 0, 0, 0, 0, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 0, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 0, 591151960645, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146722390, 0, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591151841815, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662336446840, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701778499465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27793175585, 0, 36946990113,
  40926266145, 45507556385, 0, 0, 15729124674, 18630613554, 23211909906, 27182930034, 32373957954,
  36946859634, 40926266130, 45507564594, 0, 0, 0, 0, 22583675299, 27181681059,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946997540, 40921806420, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946670149, 40926122565, 45507228229, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40920884310, 45507224630, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 41396027927, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 43861156216,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861157769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450744369, 1737073441, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073477, 0, 0, 0, 2741441093, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205366
]⟩

private def group26_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559075383, group26_pathWords29, 3, [0, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group26_pathWords29.checked 17901559075383 = true from checked_of_cells (cells := group26_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1370, some w59, some w1125, none, some w11, none, none,
  none, some w2, none, none, none, some w745, none, some w3740, none, none, none, none,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w7471, none, some w32979, none, none, none, none, none, some w4, none, some w3312,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w789,
  none, none, none, none, none, none, none, some w3086, none, none, none, none,
  none, none, none, none, none, none, some w5087, none, none, none, none, none,
  none, none, none, none, none, some w5092, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w8485, some w1673, some w188,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w254, some w7377, some w4802, some w30024,
  none, none, none, some w6441, some w1741, some w7319, none, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w1541, some w3844, some w28547, some w165, none, none, none, none,
  none, some w146, some w21, some w28116, some w160, some w897, none, none, none, none, none, none,
  some w159, some w23, some w1200, some w5597, none, none, none, none, none, none, none, some w28113,
  some w4614, none, none, none, none, none, none, none, none, none, some w28776, some w6175,
  none, none, none, none, none, none, none, none, none, some w29327, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9963,
  none, some w149, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w2740,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14850
]
private def group26_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434902833265, 517983327265, 591147587185, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 728115668290, 0, 0, 0, 0, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146738980, 0, 728115668260, 0, 0, 0, 0, 0,
  444690797125, 0, 591151960645, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591151841815, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662336446840, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701778499465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27149375601, 32373957921, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  36946671186, 40920900930, 45507229266, 0, 0, 0, 18557143459, 22583675299, 27147078051,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373957924, 36946997540, 40920900900, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946997541, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40920884310, 45507228246, 0, 0,
  0, 0, 0, 0, 0, 36946989591, 41396027927, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41396019576, 43861156216,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861022601, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1111136369, 0, 1737073441, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844201764, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844201526
]⟩

private def group26_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559009943, group26_pathWords30, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group26_pathWords30.checked 17901559009943 = true from checked_of_cells (cells := group26_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w59, some w9465, none, some w542, none, none,
  none, some w2, none, none, none, some w745, none, some w3740, none, none, none, none,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, some w6981,
  none, some w7002, none, some w67, none, none, none, none, none, some w4, none, some w3312,
  none, some w18, none, none, none, none, none, none, some w5, some w2263, none, some w32975,
  none, none, none, none, none, none, none, some w3086, none, none, none, none,
  none, none, none, none, none, none, some w5087, none, none, none, none, none,
  none, none, none, none, none, some w5092, none, none, none, none, none, none,
  none, none, none, none, none, some w10101, none, some w1443, some w14, some w1688, some w281, some w188,
  some w1448, some w141, none, none, some w17, some w4563, some w15, some w4569, some w254, some w4796, some w4802, some w142,
  none, none, none, none, some w1741, some w277, none, none, some w16, some w92, none, none,
  none, none, some w10124, some w22, none, some w3844, some w162, some w165, none, none, none, none,
  none, some w87, some w21, some w3669, some w160, some w1241, none, none, none, none, none, none,
  some w96, some w23, some w28544, some w5878, none, none, none, none, none, none, none, some w10241,
  some w4614, none, none, none, none, none, none, none, none, none, some w11524, some w6175,
  none, none, none, none, none, none, none, none, none, some w11580, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2656,
  none, some w149, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w8442,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2329
]
private def group26_pathWords31 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 517983327265, 591151841905, 0,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 728115668290, 0, 0, 0, 0, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 434774765860,
  0, 591150870820, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 591151960645, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146722390, 0, 728115594550, 0, 0, 0,
  0, 0, 0, 0, 591151841815, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662336446840, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701778499465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9751402609, 0, 18583488289, 23211909921, 27173422881, 32373953569, 36946990113,
  40926139425, 45507564321, 0, 0, 15729124674, 18583488274, 23211909906, 27173422866, 32373957954,
  36946929426, 40920900930, 45507564306, 0, 0, 0, 0, 22583675299, 27181681059,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 22457905444,
  27793174820, 0, 36946997540, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946670149, 40926122565, 45507228229, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40920827190, 45507298614, 0, 0,
  0, 0, 0, 0, 0, 36946919959, 41396027927, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41394905464, 43861156216,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843196809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1115200049, 0, 1737073441, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2740351268, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205366
]⟩

private def group26_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559075607, group26_pathWords31, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group26_pathWords31.checked 17901559075607 = true from checked_of_cells (cells := group26_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w1370, none, some w1125, none, some w13, none, none,
  none, some w2, some w136, some w1982, none, some w1880, none, some w12, none, none, none, none,
  some w6975, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w311, none, none, none, none, none, none, none, some w4, some w211, some w3310,
  none, some w9507, none, none, none, none, none, none, some w5, none, none, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, none, none, some w14, some w448, none, none,
  none, some w1275, none, none, none, none, some w15, some w26639, none, none, none, some w1349,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w87, none, none, none, some w1241, none, none, none, none, none, none,
  none, none, none, some w5596, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12441, none, none,
  some w1410, some w149, none, none, none, some w1843, none, none, none, none, some w829, some w312,
  none, none, none, some w6868, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1614, none, none, none, some w7835, none, none,
  none, none, none, none, none, none, none, some w12736
]
private def group26_pathWords32 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 434902833265, 0, 591147587185, 0,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 434926880530, 0, 591149754130,
  0, 728121033490, 0, 0, 0, 0, 370476026275, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591147398725, 0, 728115651685, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 0, 0, 23211909921, 27793175585, 0, 0,
  0, 45507560225, 0, 0, 0, 0, 23211909906, 26904987410, 0,
  0, 0, 45507560210, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 0, 0, 0, 45507228229, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507228230, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 607819889, 0, 0, 1450744369, 1737073441, 0,
  0, 0, 2844222497, 0, 0, 0, 0, 1450744370, 1737073426,
  0, 0, 0, 2739234578, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073477, 0, 0, 0, 2844201541, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844201542
]⟩

private def group26_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559013943, group26_pathWords32, 2, [0, 1, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group26_pathWords32.checked 17901559013943 = true from checked_of_cells (cells := group26_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w1452, some w1, some w3, some w137, some w182, none, some w31654, none, some w11, none, none,
  none, some w2, some w136, none, none, some w745, none, none, none, none, none, some w30236,
  some w6975, some w859, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w1699, some w7471, none, some w32977, none, none, none, none, none, some w4, some w211, some w31649,
  none, some w9507, none, none, none, none, none, none, some w1454, some w31644, none, some w32976,
  none, none, none, none, none, none, none, some w1529, none, none, none, none,
  none, none, none, none, none, none, some w1512, none, none, none, none, none,
  none, none, none, none, none, some w1532, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w4144, none, some w8552,
  some w79, some w41, none, none, some w17, some w359, some w15, none, none, some w6930, some w1694, none,
  none, none, none, some w6441, some w1741, some w7862, none, none, some w16, some w445, none, none,
  none, none, some w73, some w22, some w352, some w15226, some w11513, some w8637, none, none, none, none,
  none, some w146, some w21, some w3669, some w28715, some w1241, none, none, none, none, none, none,
  some w321, some w28072, some w28545, some w5596, none, none, none, none, none, none, none, some w376,
  some w2896, none, none, none, none, none, none, none, none, none, some w509, some w3292,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w12479, some w149, none, some w751, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1787, none, some w24447, none, none, none, none,
  none, none, none, none, none, some w4974
]
private def group26_pathWords33 : PathTable 10 := ⟨#[
  0, 160096098865, 251665994785, 298089816865, 362514326305, 434906896945, 0, 591147648625, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 591146739010,
  0, 0, 0, 0, 0, 302024984995, 370476026275, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987620, 591146738980, 0, 728115651940, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146738725, 0, 728115651685, 0, 0, 0, 0,
  0, 0, 517982987590, 591146722630, 0, 728115651910, 0, 0, 0,
  0, 0, 0, 0, 591146407015, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249490040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700387190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 26885003825, 0, 36946724465,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 0,
  36946671170, 41390925122, 0, 0, 0, 0, 18557143459, 22583675299, 26878642595,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36946670164, 41390925092, 45507228244, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946670149, 41390924837, 45507228229, 0, 0, 0,
  0, 0, 0, 32373936710, 36946670150, 40920884550, 45507228230, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390593127, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774199416,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1383635505, 1737073441, 0,
  2271560241, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073445, 0, 2309166885, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309165638
]⟩

private def group26_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559079575, group26_pathWords33, 3, [0, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group26_pathWords33.checked 17901559079575 = true from checked_of_cells (cells := group26_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w1370, none, some w1125, none, some w11, none, none,
  none, some w2, some w136, none, none, some w745, none, none, none, none, none, some w4015,
  some w6975, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w311, none, some w2706, none, none, none, none, none, some w4, some w1244, some w3085,
  none, some w19974, none, none, none, none, none, none, some w5, none, none, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w10136, none, some w8552,
  some w79, some w41, none, none, some w17, some w359, some w15, none, none, some w6930, some w1694, none,
  none, none, none, some w18123, some w1741, some w7862, none, none, some w16, some w445, none, none,
  none, none, some w73, some w22, some w582, some w4795, some w3409, some w6187, none, none, none, none,
  none, some w87, some w21, some w2813, some w6155, some w1241, none, none, none, none, none, none,
  some w321, some w23, some w1200, some w5596, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2655, none,
  some w1410, none, none, none, none, some w1843, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w8383, none, none, none,
  none, some w2115, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7835
]
private def group26_pathWords34 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 434902833265, 0, 591147587185, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 591146739010,
  0, 0, 0, 0, 0, 297998453155, 370476026275, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591147398740, 0, 728115652180, 0, 0, 0, 0, 0,
  444690797125, 517982987845, 591146738245, 0, 728115652165, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 26880940145, 0, 36946724465,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 0,
  36946671170, 41390925122, 0, 0, 0, 0, 18825578915, 22583675299, 26878642595,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946671140, 40920884820, 45507225172, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650693, 41390924357, 45507228229, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 40920884310, 45507228230, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983070241, 0, 1450744369, 0, 0,
  0, 0, 2844222497, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1416071587,
  0, 0, 0, 0, 2844221971, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844201541
]⟩

private def group26_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559015959, group26_pathWords34, 3, [0, 2, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group26_pathWords34.checked 17901559015959 = true from checked_of_cells (cells := group26_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w1370, some w59, some w1125, none, some w11, none, none,
  none, some w2, some w136, none, none, some w745, none, some w3740, none, none, none, none,
  some w6975, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w311, none, some w3204, none, none, none, none, none, some w4, some w211, some w3312,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w789,
  none, none, none, none, none, none, none, some w3086, none, none, none, none,
  none, none, none, none, none, none, some w5087, none, none, none, none, none,
  none, none, none, none, none, some w5092, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w10136, some w2211, some w188,
  some w79, some w41, none, none, some w17, some w359, some w15, none, some w254, some w6930, some w4802, some w19306,
  none, none, none, none, some w1741, some w7862, none, none, some w16, some w445, none, none,
  none, none, some w73, some w22, none, some w3844, some w4002, some w165, none, none, none, none,
  none, some w87, some w21, some w7927, some w160, some w1241, none, none, none, none, none, none,
  some w321, some w23, some w1200, some w5596, none, none, none, none, none, none, none, some w18741,
  some w4614, none, none, none, none, none, none, none, none, none, some w18976, some w6175,
  none, none, none, none, none, none, none, none, none, some w19115, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1410, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12674
]
private def group26_pathWords35 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 434902833265, 517983327265, 591147587185, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 591146739010,
  0, 728115668290, 0, 0, 0, 0, 370476026275, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 0, 728115590740, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591151960645, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591151841815, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662336446840, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701778499465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 26880940145, 32373957665, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 32373957954,
  36946671170, 40920900930, 45507229250, 0, 0, 0, 0, 22583675299, 26878642595,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946997540, 40920823380, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946671173, 40926122565, 45507228229, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 40920884310, 45507228230, 0, 0,
  0, 0, 0, 0, 0, 36946985495, 41396027927, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41395954040, 43861156216,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43859974025, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450744369, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2741441093
]⟩

private def group26_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559018007, group26_pathWords35, 3, [0, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group26_pathWords35.checked 17901559018007 = true from checked_of_cells (cells := group26_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w884, some w431, some w107, none, some w13, none, none,
  none, some w2, none, some w1491, none, none, none, some w12, none, none, none, some w1360,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w344,
  some w2182, some w3717, none, some w667, none, none, none, none, none, some w1800, none, none,
  none, some w8094, none, none, none, none, none, none, some w5335, none, none, some w32994,
  none, none, none, none, none, none, none, some w5344, none, none, none, none,
  none, none, none, none, none, none, some w5360, none, none, none, none, none,
  none, none, none, none, none, some w5370, none, none, none, none, none, none,
  none, none, none, none, none, some w971, none, some w1501, some w14, some w448, some w1690, some w1286,
  some w80, some w41, none, none, some w436, some w51, some w15, none, some w4351, some w3670, some w85, some w15497,
  none, none, none, none, some w2073, none, none, none, some w16, some w1251, none, none,
  none, none, some w73, some w22, some w895, some w4163, some w6949, some w1131, none, none, none, none,
  none, some w400, some w10190, some w9326, some w18894, some w30042, none, none, none, none, none, none,
  some w479, some w11447, some w28563, some w3416, none, none, none, none, none, none, none, some w662,
  some w11522, none, none, none, none, none, none, none, none, none, some w711, some w10329,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724, some w472, none, none, none, some w642,
  none, none, none, none, none, some w5212, none, none, none, some w12739, none, none,
  none, none, none, none, none, none, none, some w2874
]
private def group26_pathWords36 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690801745, 517983196705, 591152960545, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 444690810130, 0, 0,
  0, 728121033490, 0, 0, 0, 296661518755, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  517983000100, 591152959780, 0, 728121021220, 0, 0, 0, 0, 0,
  444690809365, 0, 0, 0, 728120836885, 0, 0, 0, 0,
  0, 0, 517983195430, 0, 0, 728117825830, 0, 0, 0,
  0, 0, 0, 0, 591149732455, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662302697080, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701238503305,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 0, 18162939425, 23211909921, 27793175585, 32373941329, 36946859553,
  40926266145, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 0, 32373949714,
  36947059986, 40926266130, 45507364114, 0, 0, 0, 0, 21783611811, 0,
  0, 0, 40926265875, 45507563811, 0, 0, 0, 0, 23211909924,
  27793174820, 32373940564, 36946662948, 41397145892, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373948949, 36947059221, 40926069525, 45507363349, 0, 0, 0,
  0, 0, 0, 32373940566, 36946858278, 40923058470, 45507354966, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41393918567, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43827406456,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372, 1737073444, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 1737073429, 0, 0, 0, 2844209685, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209446
]⟩

private def group26_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559106167, group26_pathWords36, 3, [3, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group26_pathWords36.checked 17901559106167 = true from checked_of_cells (cells := group26_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w989, some w431, some w107, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, none, none, some w1113, none, none, none, none, none, some w4, none, none,
  none, some w154, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w1501, some w14, some w448, some w1644, some w1586,
  some w80, some w41, none, none, some w17, some w51, some w15, some w1763, some w1387, some w246, some w85, some w204,
  none, none, none, some w1994, some w319, none, none, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w1388, some w1554, some w1196, none, none, none, none,
  none, some w146, some w21, some w1447, some w1182, some w189, none, none, none, none, none, none,
  some w8522, some w23, some w181, some w19314, none, none, none, none, none, none, none, some w9318,
  some w35, none, none, none, none, none, none, none, none, none, some w9358, some w37,
  none, none, none, none, none, none, none, none, none, some w9386, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1410, some w149, none, none, none, some w2532, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1787, none, none, none, some w3137, none, none,
  none, none, none, none, none, none, none, some w2874
]
private def group26_pathWords37 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690810145, 517983196705, 591152960545, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 0, 0, 728121024820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18162939425, 23211909921, 27793175585, 32373949729, 36947060001,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793175634, 32373949794,
  36947060034, 40926266130, 45507564594, 0, 0, 0, 18562386339, 22588918179, 0,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36947060004, 40926257460, 45507551540, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36947059269, 40926057285, 45507351109, 0, 0, 0,
  0, 0, 0, 32373949734, 36946650198, 40922850390, 45507364134, 0, 0,
  0, 0, 0, 0, 0, 36946858599, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41393923704, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43827488649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450744369, 1737073441, 0,
  0, 0, 2844210209, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073445, 0, 0, 0, 2844209445, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209446
]⟩

private def group26_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559106231, group26_pathWords37, 3, [0, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group26_pathWords37.checked 17901559106231 = true from checked_of_cells (cells := group26_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w65, some w3862, some w3, none, some w529, some w634, some w11723, none, some w4441, none, none,
  some w26, some w2, some w698, some w600, some w793, some w473, none, some w50, none, none, none, some w1360,
  some w609, none, none, none, none, some w3890, none, none, none, none, some w27, some w6985,
  some w4026, some w2459, none, some w580, none, none, none, none, none, some w31, none, some w3313,
  none, some w800, none, none, none, none, none, none, some w4642, none, none, some w15776,
  none, none, none, none, none, none, none, some w5081, none, none, none, none,
  none, none, none, none, none, none, some w5085, none, none, none, none, none,
  none, none, none, none, none, some w5091, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w4576, some w1572, some w1586,
  some w13138, some w1037, none, none, some w436, some w51, some w15, some w3274, some w1270, some w3670, some w1091, some w88,
  none, none, none, some w1173, some w2073, none, none, none, some w4368, some w176, none, none,
  none, none, some w201, some w82, some w7356, some w5020, some w5035, some w920, none, none, none, none,
  none, some w400, some w86, some w9326, some w5852, some w2304, none, none, none, none, none, none,
  some w9274, some w5837, some w15294, some w19312, none, none, none, none, none, none, none, some w9313,
  some w7407, none, none, none, none, none, none, none, none, none, some w9352, some w6513,
  none, none, none, none, none, none, none, none, none, some w9377, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, none,
  none, none, none, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12739
]
private def group26_pathWords38 : PathTable 10 := ⟨#[
  0, 153168078145, 251665982785, 298089816865, 0, 444690801985, 517983069505, 591152948545, 0,
  728117699905, 0, 0, 251665994770, 298089816850, 361107130210, 444690797650, 517982995810, 591152960530,
  0, 728121033010, 0, 0, 0, 296661518755, 361086028195, 0, 0,
  0, 0, 728120841235, 0, 0, 0, 0, 371390558740, 444690801940,
  517983069460, 591152960020, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 591152947525, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517982995750, 0, 0, 728117626150, 0, 0, 0,
  0, 0, 0, 0, 591146537575, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662251579000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420614025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27793175121, 32373941569, 36947060001,
  41397134657, 45507564081, 0, 0, 15729124626, 18630613554, 23211909906, 27793174866, 32373937234,
  36947059986, 41397146642, 45507564562, 0, 0, 0, 17488644515, 21783611811, 0,
  0, 0, 40926073875, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 32373941524, 36947059220, 41397146132, 45507564052, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36947059221, 41397133637, 45507552021, 0, 0, 0,
  0, 0, 0, 32373937446, 36946658598, 40922858790, 45507351846, 0, 0,
  0, 0, 0, 0, 0, 36946661991, 41390723687, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390777976, 43776288376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43777157001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 0,
  0, 0, 0, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844209685
]⟩

private def group26_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559106255, group26_pathWords38, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group26_pathWords38.checked 17901559106255 = true from checked_of_cells (cells := group26_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, some w19592, some w107, none, some w11, none, none,
  some w26, some w2, some w285, some w477, some w793, some w473, none, some w50, none, none, none, none,
  some w609, none, none, none, none, some w0, none, none, none, none, some w27, none,
  some w2909, none, none, some w397, none, none, none, none, none, some w31, some w6991, some w3313,
  none, some w19989, none, none, none, none, none, none, some w2772, none, none, some w11784,
  none, none, none, none, none, none, none, some w2915, none, none, none, none,
  none, none, none, none, none, none, some w2922, none, none, none, none, none,
  none, none, none, none, none, some w2925, none, none, none, none, none, none,
  none, none, none, none, none, none, some w7845, some w1310, some w14, some w1249, some w281, some w18736,
  some w418, some w141, none, none, some w17, some w51, some w15, some w1035, some w851, some w246, some w1091, some w142,
  none, none, none, some w1173, some w319, none, none, none, some w16, some w7434, none, none,
  none, none, some w201, some w82, some w1620, some w4165, some w684, some w1451, none, none, none, none,
  none, some w239, some w86, some w1447, some w18893, some w919, none, none, none, none, none, none,
  some w7355, some w3843, some w13102, some w19311, none, none, none, none, none, none, none, some w7926,
  some w4817, none, none, none, none, none, none, none, none, none, some w9351, some w3685,
  none, none, none, none, none, none, none, none, none, some w9375, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, none,
  some w5490, some w3514, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2204, some w24288, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230
]
private def group26_pathWords39 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 517983265345, 591152960545, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 444690813970, 517982995810, 591152960530,
  0, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  517983265300, 0, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 517982995045, 591152947525, 0, 728120836405, 0, 0, 0, 0,
  0, 0, 517983256870, 0, 0, 728117887270, 0, 0, 0,
  0, 0, 0, 0, 591150715495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662318425720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701490161545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729123905, 17825307185, 23211909921, 27793175105, 32373953569, 36946928193,
  41397146657, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793174850, 32373953554,
  36947060034, 41397146642, 45507564306, 0, 0, 0, 17488644515, 22588918179, 0,
  0, 0, 40926265875, 45507552275, 0, 0, 0, 0, 23211909908,
  27793175060, 32373954084, 36946928148, 40926261780, 45507552020, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36947059269, 40926069045, 45507551541, 0, 0, 0,
  0, 0, 0, 32373937190, 36946919718, 40923119910, 45507351590, 0, 0,
  0, 0, 0, 0, 0, 36946657895, 41394901607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390712440, 43843135096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776108425, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 0,
  2023371074, 2309182482, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371077, 2271363381, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671
]⟩

private def group26_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559106335, group26_pathWords39, 3, [1, 4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 44
  validPaths := (show group26_pathWords39.checked 17901559106335 = true from checked_of_cells (cells := group26_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w100, some w431, some w107, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, some w154, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1501, some w14, some w448, some w281, some w1286,
  some w80, some w141, none, none, some w17, some w51, some w15, some w373, some w1387, some w246, some w85, some w142,
  none, none, none, none, some w319, none, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1620, some w266, some w162, some w365, none, none, none, none,
  none, some w87, some w21, some w1447, some w1182, some w919, none, none, none, none, none, none,
  some w1283, some w23, some w181, some w5598, none, none, none, none, none, none, none, some w1468,
  some w35, none, none, none, none, none, none, none, none, none, some w1711, some w37,
  none, none, none, none, none, none, none, none, none, some w1874, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1410, some w149, none, none, none, some w2532, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1614, none, none, none, some w3520, none, none,
  none, none, none, none, none, none, none, some w2874
]
private def group26_pathWords40 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690813985, 517983196705, 591152960545, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18162939425, 23211909921, 27793175585, 32373953569, 36946859553,
  40926266145, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32373949794,
  36947060034, 40926266130, 45507564306, 0, 0, 0, 0, 22588918179, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373954084, 36946650708, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947059269, 40926057285, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 40922850390, 45507367974, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41394906744, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843217289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450744369, 1737073441, 0,
  0, 0, 2844210209, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073477, 0, 0, 0, 2844222005, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209446
]⟩

private def group26_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559106359, group26_pathWords40, 3, [0, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group26_pathWords40.checked 17901559106359 = true from checked_of_cells (cells := group26_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w2905, none, some w3, none, none, some w634, none, none, some w3205, none, none,
  some w26, some w2, some w698, some w477, some w793, some w473, none, some w50, none, none, none, some w1360,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, some w344,
  some w2909, some w19698, none, some w397, none, none, none, none, none, some w31, none, some w3313,
  none, some w800, none, none, none, none, none, none, some w2772, none, none, some w11784,
  none, none, none, none, none, none, none, some w2915, none, none, none, none,
  none, none, none, none, none, none, some w2922, none, none, none, none, none,
  none, none, none, none, none, some w2925, none, none, none, none, none, none,
  none, none, none, none, none, some w10103, some w130, some w139, some w14, some w2252, some w2751, some w1067,
  some w4603, some w141, none, none, some w436, some w51, some w15, some w3658, some w851, some w3670, some w1091, some w142,
  none, none, none, some w1173, some w2073, none, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, some w895, some w4165, some w684, some w1451, none, none, none, none,
  none, some w400, some w86, some w9326, some w5852, some w2304, none, none, none, none, none, none,
  some w10191, some w3843, some w13102, some w30043, none, none, none, none, none, none, none, some w10239,
  some w4817, none, none, none, none, none, none, none, none, none, some w10295, some w3685,
  none, none, none, none, none, none, none, none, none, some w10331, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, some w312,
  none, none, none, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5212, none, none, none, some w12739, none, none,
  none, none, none, none, none, none, none, some w2874
]
private def group26_pathWords41 : PathTable 10 := ⟨#[
  0, 165232129345, 0, 298089816865, 0, 0, 517983069505, 0, 0,
  728120833345, 0, 0, 251665994770, 298089816850, 361107130210, 444690813970, 517982995810, 591152960530,
  0, 728121033010, 0, 0, 0, 296661518755, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  517983265300, 591152947540, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 591152947525, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983256870, 0, 0, 728117887270, 0, 0, 0,
  0, 0, 0, 0, 591150715495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662318425720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701490161545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10327008081, 15729124673, 18630613553, 23211909921, 27793175873, 32373954081, 36946732353,
  40926065985, 45507564321, 0, 0, 15729124626, 18630613554, 23211909906, 27793175826, 32373953554,
  36947059986, 41397146642, 45507564306, 0, 0, 0, 17488644515, 21783611811, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373940564, 36946928148, 40926261780, 45507552020, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36947059221, 41397133637, 45507552021, 0, 0, 0,
  0, 0, 0, 32373952806, 36946919718, 40923119910, 45507367206, 0, 0,
  0, 0, 0, 0, 0, 36946907751, 41394901607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41394710136, 43843135096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43840071561, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 1737073426,
  0, 0, 0, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073429, 0, 0, 0, 2844209685, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209446
]⟩

private def group26_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559106383, group26_pathWords41, 3, [1, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 42
  validPaths := (show group26_pathWords41.checked 17901559106383 = true from checked_of_cells (cells := group26_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w2905, some w3862, some w3, none, some w529, some w634, some w11723, none, some w3205, none, none,
  some w26, some w2, some w698, some w477, some w793, some w473, none, some w50, none, none, none, some w476,
  some w609, none, none, none, none, some w3890, none, none, none, none, some w27, some w3079,
  some w2909, some w2459, none, some w397, none, none, none, none, none, some w31, none, some w3313,
  none, some w800, none, none, none, none, none, none, some w2772, none, none, some w11784,
  none, none, none, none, none, none, none, some w2915, none, none, none, none,
  none, none, none, none, none, none, some w2922, none, none, none, none, none,
  none, none, none, none, none, some w2925, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w1972, some w2751, some w1586,
  some w13138, some w141, none, none, none, some w51, some w15, none, some w851, some w1273, some w1091, some w142,
  none, none, none, some w1173, none, none, none, none, some w4368, some w176, none, none,
  none, none, some w201, some w82, some w8524, some w4165, some w684, some w30044, none, none, none, none,
  none, some w146, some w86, none, some w5852, some w919, none, none, none, none, none, none,
  some w159, some w3843, some w13102, some w1003, none, none, none, none, none, none, none, some w200,
  some w4817, none, none, none, none, none, none, none, none, none, some w234, some w3685,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, some w3051, none, none,
  none, none, some w7788, some w11136, none, none, none, none, none, none, none, none,
  some w11115, some w3514, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230
]
private def group26_pathWords42 : PathTable 10 := ⟨#[
  0, 165232129345, 251665982785, 298089816865, 0, 444690801985, 517983069505, 591152948545, 0,
  728120833345, 0, 0, 251665994770, 298089816850, 361107130210, 444690813970, 517982995810, 591152960530,
  0, 728121033010, 0, 0, 0, 279800416675, 361086028195, 0, 0,
  0, 0, 728120841235, 0, 0, 0, 0, 371390558740, 444690813460,
  517983265300, 591152960020, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 591152947525, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983256870, 0, 0, 728117887270, 0, 0, 0,
  0, 0, 0, 0, 591150715495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662318425720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701490161545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27793175841, 32373954081, 36947060001,
  41397134657, 45507564321, 0, 0, 0, 18630613554, 23211909906, 0, 32373953554,
  36946658658, 41397146642, 45507564306, 0, 0, 0, 17488644515, 0, 0,
  0, 0, 40926073875, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 32373953044, 36946928148, 40926261780, 45507367444, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 41397133637, 45507551541, 0, 0, 0,
  0, 0, 0, 32373936726, 36946919718, 40923119910, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41394901607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43843135096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 645438001, 0, 0, 0, 0, 2023372065,
  2309183009, 0, 0, 0, 0, 0, 0, 0, 0,
  2023372130, 2309182482, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671
]⟩

private def group26_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559106447, group26_pathWords42, 3, [0, 1, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group26_pathWords42.checked 17901559106447 = true from checked_of_cells (cells := group26_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w65, some w3862, some w3, none, some w529, some w634, some w11723, none, some w4441, none, none,
  some w26, some w2, some w730, some w600, some w793, some w473, none, some w50, none, none, none, some w5055,
  some w609, none, none, none, none, some w3890, none, none, none, none, some w27, some w109,
  some w8039, some w2459, none, some w580, none, none, none, none, none, some w31, some w9441, some w3313,
  none, some w800, none, none, none, none, none, none, some w6993, none, none, some w19979,
  none, none, none, none, none, none, none, some w7001, none, none, none, none,
  none, none, none, none, none, none, some w7009, none, none, none, none, none,
  none, none, none, none, none, some w7016, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, none, some w1572, some w1586,
  some w13138, some w1037, none, none, none, some w1540, some w15, none, some w1270, some w1273, some w1091, some w88,
  none, none, none, some w1173, some w7854, none, none, none, some w4368, some w176, none, none,
  none, none, some w201, some w82, some w11385, some w5020, some w5035, some w920, none, none, none, none,
  none, some w146, some w8519, some w13044, some w5852, some w4387, none, none, none, none, none, none,
  some w159, some w6931, some w18881, some w1003, none, none, none, none, none, none, none, some w200,
  some w6945, none, none, none, none, none, none, none, none, none, some w234, some w6960,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, none,
  some w14606, some w14668, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2282, some w17572, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2527
]
private def group26_pathWords43 : PathTable 10 := ⟨#[
  0, 153168078145, 251665982785, 298089816865, 0, 444690801985, 517983069505, 591152948545, 0,
  728117699905, 0, 0, 251665994770, 298089816850, 361154255410, 444690797650, 517982995810, 591152960530,
  0, 728121033010, 0, 0, 0, 296913176995, 361086028195, 0, 0,
  0, 0, 728120841235, 0, 0, 0, 0, 371390558740, 444690797140,
  517983065620, 591152960020, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 517983068485, 591152947525, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983065110, 0, 0, 728117695510, 0, 0, 0,
  0, 0, 0, 0, 591147647335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662269335160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700704712585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 0, 32373941569, 36947060001,
  41397134657, 45507564081, 0, 0, 0, 17556871730, 23211909906, 0, 32373937234,
  36946658658, 41397146642, 45507564562, 0, 0, 0, 17488644515, 22035270051, 0,
  0, 0, 40926073875, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 32373941780, 36947059220, 41397146132, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373937701, 36947058981, 41397133637, 45507547941, 0, 0, 0,
  0, 0, 0, 32373936726, 36946727958, 40922928150, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41391833447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43794044536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 0,
  2023371106, 2309191186, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371045, 2309166629, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309169511
]⟩

private def group26_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559107215, group26_pathWords43, 3, [1, 4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group26_pathWords43.checked 17901559107215 = true from checked_of_cells (cells := group26_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w1558, some w107, none, some w11, none, none,
  none, some w2, none, none, some w1117, none, none, some w8093, none, none, none, some w5055,
  some w1252, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w7463, some w19697, none, some w19978, none, none, none, none, none, some w4, some w3561, some w7474,
  none, some w1177, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w1310, some w14, none, some w11384, some w1586,
  some w418, some w41, none, none, some w17, some w51, some w15, none, some w9276, some w1693, some w10271, some w19313,
  none, none, none, some w2741, some w7854, none, none, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w3985, some w9325, some w18879, some w1506, none, none, none, none,
  none, some w146, some w8519, some w13044, some w9360, some w4387, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1410, none, some w10008, some w7272, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2282, some w17572, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2527
]
private def group26_pathWords44 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983061345, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  0, 728117634370, 0, 0, 0, 296913176995, 361337686435, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517983003940, 591152943700, 0, 728117634340, 0, 0, 0, 0, 0,
  444690797125, 517983003205, 591152943685, 0, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 17825307185, 23211909921, 0, 32373941601, 36947060001,
  41397146657, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373937746,
  36946666818, 40922867010, 45507352146, 0, 0, 0, 17740302755, 22035270051, 0,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373937700, 36947058980, 40922866980, 45507547940, 0, 0, 0, 0,
  0, 27793174821, 32373937701, 36947058981, 41397129797, 45507547941, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450744369, 0, 2023371361,
  2309191201, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371045, 2309166629, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309169511
]⟩

private def group26_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559107223, group26_pathWords44, 3, [0, 4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group26_pathWords44.checked 17901559107223 = true from checked_of_cells (cells := group26_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, some w13351, some w107, none, some w11, none, none,
  none, some w2, none, none, some w1117, none, none, some w7025, none, none, none, none,
  some w1252, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w6994, none, none, some w67, none, none, none, none, none, some w4, some w3561, some w7474,
  none, some w1177, none, none, none, none, none, none, some w6556, none, none, some w32995,
  none, none, none, none, none, none, none, some w7473, none, none, none, none,
  none, none, none, none, none, none, some w7496, none, none, none, none, none,
  none, none, none, none, none, some w7501, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1310, some w14, none, some w281, some w15231,
  some w418, some w141, none, none, some w17, some w51, some w15, some w373, some w10192, some w1693, some w10274, some w142,
  none, none, none, some w2741, some w319, none, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w3985, some w9320, some w162, some w1506, none, none, none, none,
  none, some w87, some w21, some w4794, some w9360, some w919, none, none, none, none, none, none,
  some w1283, some w9319, some w28564, some w5598, none, none, none, none, none, none, none, some w1468,
  some w10297, none, none, none, none, none, none, none, none, none, some w1711, some w10332,
  none, none, none, none, none, none, none, none, none, some w1874, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1410, none, some w10008, some w2067, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1139, some w631, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2527
]
private def group26_pathWords45 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 517983257185, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  0, 728120767810, 0, 0, 0, 0, 361337686435, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983265060, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 517983003205, 591152943685, 0, 728120767045, 0, 0, 0, 0,
  0, 0, 517983257110, 0, 0, 728117887510, 0, 0, 0,
  0, 0, 0, 0, 591150719335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662318487160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701491144585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 17825307185, 23211909921, 0, 32373953569, 36946920033,
  41397146657, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32373954066,
  36946666818, 40926000450, 45507564306, 0, 0, 0, 17740302755, 22588918179, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373937700, 36946927908, 40926261540, 45507547940, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946666053, 41397129797, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946919958, 40923120150, 45507367974, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 41394905447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41394906744, 43843196536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843217289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450744369, 0, 2023371361,
  2309182497, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333, 2309165637, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309169511
]⟩

private def group26_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559107351, group26_pathWords45, 3, [0, 4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group26_pathWords45.checked 17901559107351 = true from checked_of_cells (cells := group26_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w529, some w59, some w107, none, some w1046, none, none,
  some w26, some w2, some w285, some w600, some w422, some w473, none, some w3452, none, none, none, some w476,
  none, none, none, none, none, some w0, none, none, none, none, some w27, some w109,
  some w2692, some w2459, none, some w10480, none, none, none, none, none, some w2997, none, none,
  none, some w10482, none, none, none, none, none, none, some w3307, none, none, some w13497,
  none, none, none, none, none, none, none, some w3309, none, none, none, none,
  none, none, none, none, none, none, some w3321, none, none, none, none, none,
  none, none, none, none, none, some w3326, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w1249, some w1673, some w188,
  some w1483, some w41, none, none, some w17, some w51, some w15, some w1035, some w254, some w607, some w4804, some w88,
  none, none, none, some w522, none, none, none, none, some w16, some w176, none, none,
  none, none, some w201, some w82, some w1541, some w3996, some w11481, some w546, none, none, none, none,
  none, some w146, some w5261, none, some w13110, some w897, none, none, none, none, none, none,
  some w159, some w5836, some w13101, some w1003, none, none, none, none, none, none, none, some w200,
  some w6499, none, none, none, none, none, none, none, none, none, some w234, some w6956,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, some w312,
  none, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1787, none, none, none, some w3137, none, none,
  none, none, none, none, none, none, none, some w2144
]
private def group26_pathWords46 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690801985, 517983327265, 591152960545, 0,
  728117957665, 0, 0, 251665994770, 298089816850, 371390558530, 444690797650, 517983327250, 591152960530,
  0, 728117957650, 0, 0, 0, 279800416675, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 444690797140,
  517983326740, 591152960020, 0, 728117957140, 0, 0, 0, 0, 0,
  444690797605, 0, 0, 0, 728120890405, 0, 0, 0, 0,
  0, 0, 517982995030, 0, 0, 728117625430, 0, 0, 0,
  0, 0, 0, 0, 591146526055, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662251394680, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700417664905,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27793175105, 32373957921, 36946990113,
  40923190305, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793174850, 32373957954,
  36946990098, 40923190290, 45507564562, 0, 0, 0, 17807411619, 0, 0,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 32373957924, 36946989588, 40923189780, 45507555860, 0, 0, 0, 0,
  0, 27793174821, 32373937189, 0, 40926123045, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946657878, 40922858070, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390712167, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43776104056,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 1737073426,
  0, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073445, 0, 0, 0, 2844209445, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209750
]⟩

private def group26_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559108255, group26_pathWords46, 3, [1, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group26_pathWords46.checked 17901559108255 = true from checked_of_cells (cells := group26_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w2683, none, some w3, none, some w989, none, none, none, some w13, none, none,
  some w26, some w2, some w824, some w600, some w422, some w473, none, some w12, none, none, none, some w476,
  none, none, none, none, none, some w56, none, none, none, none, some w27, some w109,
  some w2692, some w2459, none, some w10480, none, none, none, none, none, some w2307, none, none,
  none, some w11787, none, none, none, none, none, none, some w2456, none, none, some w11783,
  none, none, none, none, none, none, none, some w2458, none, none, none, none,
  none, none, none, none, none, none, some w2465, none, none, none, none, none,
  none, none, none, none, none, some w2470, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, none, some w1644, some w1586,
  some w80, some w7996, none, none, none, some w51, some w15, some w1845, some w1270, some w607, some w85, some w8643,
  none, none, none, none, none, none, none, none, some w123, some w176, none, none,
  none, none, some w201, some w82, some w352, some w3996, some w11481, some w546, none, none, none, none,
  none, some w146, some w7357, none, some w28597, some w897, none, none, none, none, none, none,
  some w159, some w7928, some w18882, some w1003, none, none, none, none, none, none, none, some w200,
  some w8587, none, none, none, none, none, none, none, none, none, some w234, some w7977,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724, some w1569, none, none, none, some w3138,
  none, none, none, none, none, some w1787, none, none, none, some w3137, none, none,
  none, none, none, none, none, none, none, some w2144
]
private def group26_pathWords47 : PathTable 10 := ⟨#[
  0, 160650863425, 0, 298089816865, 0, 444690810145, 0, 0, 0,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 444690797650, 517983327250, 591152960530,
  0, 728121033490, 0, 0, 0, 279800416675, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  517983326740, 591152960020, 0, 728117957140, 0, 0, 0, 0, 0,
  444690809125, 0, 0, 0, 728120901925, 0, 0, 0, 0,
  0, 0, 517983179350, 0, 0, 728117809750, 0, 0, 0,
  0, 0, 0, 0, 591149475175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662298580600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701172639625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 0, 32373949729, 36947060001,
  40926266145, 45507364129, 0, 0, 0, 18630613554, 23211909906, 27793175570, 32373937234,
  36946990098, 40926266130, 45507556370, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265635, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 32373936724, 36946989588, 40923189780, 45507555860, 0, 0, 0, 0,
  0, 27793174821, 32373948709, 0, 40926134565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946842198, 40923042390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41393661287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43823289976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372, 1737073428, 0, 0, 0, 2844209684, 0, 0, 0,
  0, 0, 1737073445, 0, 0, 0, 2844209445, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209750
]⟩

private def group26_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559108271, group26_pathWords47, 3, [3, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group26_pathWords47.checked 17901559108271 = true from checked_of_cells (cells := group26_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w989, some w59, some w107, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, none, none, some w1113, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w448, some w1644, some w188,
  some w80, some w3073, none, none, some w17, some w51, some w15, some w1763, some w254, some w246, some w85, some w204,
  none, none, none, some w522, none, none, none, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w1541, some w1388, some w1554, some w165, none, none, none, none,
  none, some w146, some w21, none, some w160, some w897, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1410, some w149, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1787, none, none, none, some w3137, none, none,
  none, none, none, none, none, none, none, some w2144
]
private def group26_pathWords48 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690810145, 517983327265, 591152960545, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 0, 728121024820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27793175585, 32373949729, 36946990113,
  40926266145, 45507556385, 0, 0, 15729124674, 18630613554, 23211909906, 27793175634, 32373957954,
  36947060034, 40926266130, 45507564594, 0, 0, 0, 17807411619, 0, 0,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373957924, 36947060004, 40926257460, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450744369, 1737073441, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073445, 0, 0, 0, 2844209445, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209750
]⟩

private def group26_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559108279, group26_pathWords48, 3, [0, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group26_pathWords48.checked 17901559108279 = true from checked_of_cells (cells := group26_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w59, some w107, none, some w1046, none, none,
  some w26, some w2, some w285, none, some w422, some w473, none, some w3452, none, none, none, none,
  some w609, none, none, none, none, some w0, none, none, none, none, some w27, none,
  some w72, none, none, some w705, none, none, none, none, none, some w31, some w2835, some w3313,
  none, some w374, none, none, none, none, none, none, some w34, none, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w7845, some w1310, some w14, some w1249, some w27398, some w188,
  some w1483, some w41, none, none, some w17, some w51, some w15, some w1035, some w254, some w607, some w4804, some w88,
  none, none, none, some w1173, some w319, none, none, none, some w16, some w7434, none, none,
  none, none, some w201, some w82, some w3401, some w5020, some w1239, some w546, none, none, none, none,
  none, some w239, some w86, some w3540, some w564, some w739, none, none, none, none, none, none,
  some w7355, some w90, some w761, some w19311, none, none, none, none, none, none, none, some w7926,
  some w113, none, none, none, none, none, none, none, none, none, some w9351, some w114,
  none, none, none, none, none, none, none, none, none, some w9375, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, none,
  some w5490, some w11119, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2204, some w4970, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230
]
private def group26_pathWords49 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983327265, 591152960545, 0,
  728117957665, 0, 0, 251665994770, 298089816850, 371390558530, 0, 517983327250, 591152960530,
  0, 728117957650, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 728117618260, 0, 0, 0, 0, 0,
  444690800965, 517983314245, 591152947525, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729123905, 17825307185, 23211909921, 27793175105, 32373957185, 36946990113,
  40923190305, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793174850, 32373957954,
  36946990098, 40923190290, 45507564562, 0, 0, 0, 17488644515, 22588918179, 0,
  0, 0, 40926265875, 45507552275, 0, 0, 0, 0, 23211909908,
  27793175060, 32373957140, 36947059220, 40922850900, 45507555860, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946977093, 40926126405, 45507354949, 0, 0, 0,
  0, 0, 0, 32373937190, 36946711638, 40922911830, 45507351590, 0, 0,
  0, 0, 0, 0, 0, 36946657895, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390712440, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776108425, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 0,
  2023371074, 2268484626, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371077, 2271420741, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671
]⟩

private def group26_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559110175, group26_pathWords49, 3, [1, 4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 42
  validPaths := (show group26_pathWords49.checked 17901559110175 = true from checked_of_cells (cells := group26_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w65, some w3862, some w3, none, some w529, some w13352, some w11723, none, some w3333, none, none,
  some w26, some w2, some w698, some w600, some w422, some w473, none, some w3452, none, none, none, some w476,
  some w609, none, none, none, none, some w3890, none, none, none, none, some w27, some w109,
  some w2692, some w2459, none, some w10480, none, none, none, none, none, some w31, some w2835, some w3313,
  none, some w374, none, none, none, none, none, none, some w4642, none, none, some w15776,
  none, none, none, none, none, none, none, some w5081, none, none, none, none,
  none, none, none, none, none, none, some w5085, none, none, none, none, none,
  none, none, none, none, none, some w5091, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, none, some w1673, some w1586,
  some w6150, some w15498, none, none, none, some w51, some w15, none, some w1270, some w607, some w4804, some w88,
  none, none, none, some w1173, none, none, none, none, some w4368, some w176, none, none,
  none, none, some w201, some w82, some w3401, some w3996, some w11481, some w546, none, none, none, none,
  none, some w146, some w86, some w3540, some w564, some w897, none, none, none, none, none, none,
  some w159, some w5837, some w15294, some w1003, none, none, none, none, none, none, none, some w200,
  some w7407, none, none, none, none, none, none, none, none, none, some w234, some w6513,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, none,
  some w17475, some w11119, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2282, some w24467, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230
]
private def group26_pathWords50 : PathTable 10 := ⟨#[
  0, 153168078145, 251665982785, 298089816865, 0, 444690801985, 517983315265, 591152948545, 0,
  728120894785, 0, 0, 251665994770, 298089816850, 361107130210, 444690797650, 517983327250, 591152960530,
  0, 728117957650, 0, 0, 0, 279800416675, 361086028195, 0, 0,
  0, 0, 728120841235, 0, 0, 0, 0, 371390558740, 444690797140,
  517983326740, 591152960020, 0, 728117957140, 0, 0, 0, 0, 0,
  444690800965, 517983314245, 591152947525, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517982995750, 0, 0, 728117626150, 0, 0, 0,
  0, 0, 0, 0, 591146537575, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662251579000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420614025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 0, 32373957921, 36947060001,
  40926127425, 45507372321, 0, 0, 0, 18630613554, 23211909906, 0, 32373937234,
  36946990098, 40923190290, 45507564562, 0, 0, 0, 17488644515, 0, 0,
  0, 0, 40926073875, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 32373957140, 36946989588, 40923189780, 45507555860, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 36946977093, 40926126405, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946658598, 40922858790, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390723687, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43776288376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 0,
  2023372370, 2268484626, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371045, 2309191205, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671
]⟩

private def group26_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559110287, group26_pathWords50, 3, [1, 4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group26_pathWords50.checked 17901559110287 = true from checked_of_cells (cells := group26_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w2905, none, some w3, none, none, some w634, none, none, some w3205, none, none,
  some w26, some w2, some w698, some w477, some w422, some w473, none, some w2472, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w2909, none, none, some w397, none, none, none, none, none, some w31, some w2835, some w3313,
  none, some w374, none, none, none, none, none, none, some w2772, none, none, some w11784,
  none, none, none, none, none, none, none, some w2915, none, none, none, none,
  none, none, none, none, none, none, some w2922, none, none, none, none, none,
  none, none, none, none, none, some w2925, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w2252, some w2751, some w1067,
  some w4603, some w141, none, none, none, some w51, some w15, none, some w851, some w607, some w3410, some w142,
  none, none, none, some w1173, none, none, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, some w3401, some w4165, some w684, some w546, none, none, none, none,
  none, some w239, some w86, some w3540, some w564, some w919, none, none, none, none, none, none,
  some w232, some w3843, some w13102, some w1434, none, none, none, none, none, none, none, some w268,
  some w4817, none, none, none, none, none, none, none, none, none, some w337, some w3685,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, none,
  some w11115, some w7791, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2204, some w4970, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230
]
private def group26_pathWords51 : PathTable 10 := ⟨#[
  0, 165232129345, 0, 298089816865, 0, 0, 517983069505, 0, 0,
  728120833345, 0, 0, 251665994770, 298089816850, 361107130210, 444690813970, 517983327250, 591152960530,
  0, 728120906770, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983265300, 0, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 517983314245, 591152947525, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983256870, 0, 0, 728117887270, 0, 0, 0,
  0, 0, 0, 0, 591150715495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662318425720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701490161545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27793175873, 32373954081, 36946732353,
  40926065985, 45507564321, 0, 0, 0, 18630613554, 23211909906, 0, 32373953554,
  36946990098, 40926139410, 45507564306, 0, 0, 0, 17488644515, 0, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373957140, 36946928148, 40926261780, 45507555860, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946977093, 40926126405, 45507551541, 0, 0, 0,
  0, 0, 0, 32373937238, 36946919718, 40923119910, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41394901607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43843135096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 0,
  2023372130, 2271433746, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371077, 2271420741, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671
]⟩

private def group26_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559110415, group26_pathWords51, 3, [1, 4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group26_pathWords51.checked 17901559110415 = true from checked_of_cells (cells := group26_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w100, some w3873, some w107, none, some w13, none, none,
  none, some w2, some w136, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, some w211, none,
  none, some w3012, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w448, some w281, some w7379,
  some w80, some w1275, none, none, some w17, some w359, some w15, some w373, some w6922, some w246, some w85, some w1349,
  none, none, none, none, none, none, none, none, some w16, some w445, none, none,
  none, none, some w73, some w22, none, none, some w162, some w365, none, none, none, none,
  none, some w87, some w21, some w871, some w5031, some w4388, none, none, none, none, none, none,
  some w321, some w23, some w181, some w1487, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1410, some w149, none, none, none, some w2532, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1614, none, none, none, some w14858, none, none,
  none, none, none, none, none, none, none, some w6880
]
private def group26_pathWords52 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 444690813985, 517983265825, 591152960545, 0,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 0, 728120959285, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27793175585, 32373953569, 36946928673,
  40926266145, 45507560225, 0, 0, 15729124674, 18916942610, 23211909906, 27793175874, 32373954114,
  36947060034, 40926266130, 45507560210, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650213, 40926191925, 45507559989, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 40922850390, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450744369, 1737073441, 0,
  0, 0, 2844210209, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073477, 0, 0, 0, 2844222517, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209734
]⟩

private def group26_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559112503, group26_pathWords52, 3, [0, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group26_pathWords52.checked 17901559112503 = true from checked_of_cells (cells := group26_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w1558, some w107, none, some w11, none, none,
  none, some w2, some w136, none, some w1117, none, none, some w8093, none, none, none, none,
  some w1252, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w401, none, none, some w3741, none, none, none, none, none, some w4, some w5334, some w7474,
  none, some w1177, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, none, some w11383, some w2814,
  some w418, some w41, none, none, some w17, some w359, some w15, none, some w9275, some w1693, some w10271, some w30038,
  none, none, none, some w2741, none, none, none, none, some w16, some w445, none, none,
  none, none, some w73, some w22, some w2291, some w9325, some w6491, some w1506, none, none, none, none,
  none, some w87, some w21, some w8550, some w9360, some w189, none, none, none, none, none, none,
  some w321, some w23, some w181, some w1487, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, some w14445, none, none,
  some w1410, none, none, none, none, some w545, none, none, none, none, some w829, none,
  none, none, none, some w2963, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12677
]
private def group26_pathWords53 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983061345, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 517983003970, 0,
  0, 728117634370, 0, 0, 0, 0, 361337686435, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 0, 0, 728117679700, 0, 0, 0, 0, 0,
  444690797125, 517983049285, 591152943685, 0, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 0, 32373941345, 36947059745,
  41397146657, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 32373937730,
  36946666818, 40922867010, 45507352130, 0, 0, 0, 17740302755, 0, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 32373937748, 36947058980, 40922912340, 45507547940, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946712133, 41397129797, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 40922850390, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 598312801, 0, 0, 1450744369, 0, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 1450744370, 0,
  0, 0, 0, 2844221746, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2742424133
]⟩

private def group26_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559113239, group26_pathWords53, 3, [0, 1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group26_pathWords53.checked 17901559113239 = true from checked_of_cells (cells := group26_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w59, some w107, none, some w1046, none, none,
  some w26, some w2, some w136, none, some w422, some w473, none, some w3452, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w833, none,
  none, some w374, none, none, none, none, none, none, some w34, none, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w1249, some w2211, some w188,
  some w1483, some w41, none, none, some w1478, some w359, some w15, some w1035, some w7358, some w607, some w4804, some w88,
  none, none, none, none, none, none, none, none, some w16, some w445, none, none,
  none, none, some w201, some w82, none, none, none, some w546, none, none, none, none,
  none, some w239, some w86, some w2339, some w564, some w739, none, none, none, none, none, none,
  some w1420, some w90, some w761, some w8639, none, none, none, none, none, none, none, some w1645,
  some w113, none, none, none, none, none, none, none, none, none, some w1768, some w114,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, none,
  none, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4761
]
private def group26_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983327265, 591152960545, 0,
  728117957665, 0, 0, 251665994770, 298089816850, 362514326290, 0, 517983327250, 591152960530,
  0, 728117957650, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 0, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27793175105, 32373957665, 36946990113,
  40923190305, 45507564577, 0, 0, 15729124370, 18916942610, 23211909906, 27793174850, 32373957650,
  36946990098, 40923190290, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 0, 45507555860, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946711653, 40926126405, 45507354949, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711638, 40922911830, 45507354950, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572600, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 0,
  0, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844209477
]⟩

private def group26_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559116319, group26_pathWords54, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group26_pathWords54.checked 17901559116319 = true from checked_of_cells (cells := group26_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w1452, some w1, some w3, some w137, none, some w59, some w107, none, some w1046, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w1699, none, none, some w801, none, none, none, none, none, some w4, some w211, none,
  none, some w18, none, none, none, none, none, none, some w1454, none, none, some w7024,
  none, none, none, none, none, none, none, some w1529, none, none, none, none,
  none, none, none, none, none, none, some w1512, none, none, none, none, none,
  none, none, none, none, none, some w1532, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, none, some w2211, some w188,
  some w1483, some w41, none, none, some w17, some w359, some w15, none, some w254, some w246, none, some w1695,
  none, none, none, some w522, some w5241, none, none, none, some w16, some w445, none, none,
  none, none, some w73, some w22, some w1541, some w1388, some w2214, some w165, none, none, none, none,
  none, some w146, some w11388, some w10245, some w160, some w897, none, none, none, none, none, none,
  some w321, some w2759, some w9341, some w1487, none, none, none, none, none, none, none, some w376,
  some w2896, none, none, none, none, none, none, none, none, none, some w509, some w3292,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1410, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3137
]
private def group26_pathWords55 : PathTable 10 := ⟨#[
  0, 160096098865, 251665994785, 298089816865, 362514326305, 0, 517983327265, 591152960545, 0,
  728117957665, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987620, 0, 0, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987590, 0, 0, 728117617990, 0, 0, 0,
  0, 0, 0, 0, 591146407015, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249490040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700387190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 0, 32373957665, 36946990113,
  40923190305, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 32373957954,
  36947060034, 0, 45507372354, 0, 0, 0, 17807411619, 22085601699, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 32373957924, 36947060004, 40926122580, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373957669, 36947059749, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650438, 40922850630, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390593127, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774199416,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450744369, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844209445
]⟩

private def group26_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559116439, group26_pathWords55, 3, [0, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group26_pathWords55.checked 17901559116439 = true from checked_of_cells (cells := group26_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w107, none, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w2832,
  none, some w3717, none, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w5619, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w2533, some w14, some w2493, some w1690, some w1586,
  some w418, some w41, none, none, some w436, some w51, some w15, some w3274, some w1413, some w3670, none, some w1132,
  none, none, none, some w2742, none, some w2885, none, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w6921, some w1388, some w6949, some w1131, none, none, none, none,
  none, some w400, some w21, some w284, none, some w189, none, none, none, none, none, none,
  some w479, some w13042, some w181, some w3416, none, none, none, none, none, none, none, some w6138,
  some w35, none, none, none, none, none, none, none, none, none, some w6500, some w37,
  none, none, none, none, none, none, none, none, none, some w6514, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2656,
  none, some w149, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6084
]
private def group26_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797860,
  0, 591152959780, 0, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146599030, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18563504689, 23211909921, 27153439281, 32373941329, 36947060001,
  41397146657, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 27793174866, 32373937474,
  36947059986, 0, 45507563826, 0, 0, 0, 18541414819, 0, 27131349411,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373937444, 36947060004, 41397145892, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 36946650981, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373940566, 36947042646, 40922850390, 45507354966, 0, 0,
  0, 0, 0, 0, 0, 36946662439, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390785144, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43777271689, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1115200049, 0, 1737073441, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205398
]⟩

private def group26_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559169751, group26_pathWords56, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group26_pathWords56.checked 17901559169751 = true from checked_of_cells (cells := group26_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w97, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w1443, some w14, some w1972, some w281, some w1586,
  some w418, some w141, none, none, some w17, some w51, some w15, some w373, none, some w246, none, some w142,
  none, none, none, some w522, none, some w277, none, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w1388, some w162, some w365, none, none, none, none,
  none, some w146, some w21, some w284, none, some w189, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2656,
  none, some w149, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2144
]
private def group26_pathWords57 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146415700, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18583488289, 23211909921, 27793175841, 32373953569, 36947060001,
  41397146657, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 0,
  36947060034, 0, 45507564306, 0, 0, 0, 17807411619, 0, 27181681059,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36947060004, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946650981, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1115200049, 0, 1737073441, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209750
]⟩

private def group26_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559169943, group26_pathWords57, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group26_pathWords57.checked 17901559169943 = true from checked_of_cells (cells := group26_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, some w182, some w1558, some w107, none, some w11, none, none,
  none, some w2, none, none, some w1117, none, none, some w8093, none, none, none, some w1952,
  some w1252, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w7463, some w19697, none, some w19978, none, none, none, none, none, some w4, none, some w7474,
  none, some w1177, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w4202, none, none, none, none,
  none, none, none, none, none, none, some w4430, none, none, none, none, none,
  none, none, none, none, none, some w4434, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w2533, some w14, some w2493, some w11384, some w1586,
  some w418, some w41, none, none, some w17, some w51, some w15, none, some w9276, some w1693, some w10271, some w19313,
  none, none, none, some w2741, some w6100, some w277, none, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w9325, some w18879, some w1506, none, none, none, none,
  none, some w146, some w21, some w13044, some w9360, some w4387, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w15223,
  some w5568, none, none, none, none, none, none, none, none, none, some w15325, some w5288,
  none, none, none, none, none, none, none, none, none, some w15387, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w12479, some w149, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1787, none, none, none, some w3137, none, none,
  none, none, none, none, none, none, none, some w10099
]
private def group26_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 434906896945, 517983061345, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  0, 728117634370, 0, 0, 0, 297982724515, 361337686435, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517983003940, 591152943700, 0, 728117634340, 0, 0, 0, 0, 0,
  444690797125, 0, 591152943685, 0, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146669095, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662253683320, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700454283145,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18563504689, 23211909921, 27153439281, 32373941601, 36947060001,
  41397146657, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373937746,
  36946666818, 40922867010, 45507352146, 0, 0, 0, 17740302755, 23104817571, 27181681059,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36947058980, 40922866980, 45507547940, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36947058981, 41397129797, 45507547941, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946666791, 41390855207, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390854776, 43778392696,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43778385801, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1383635505, 1737073441, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073445, 0, 0, 0, 2844209445, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209686
]⟩

private def group26_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559170711, group26_pathWords58, 3, [0, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 42
  validPaths := (show group26_pathWords58.checked 17901559170711 = true from checked_of_cells (cells := group26_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w182, none, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, some w97, none, some w705, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w2533, some w14, some w2493, none, some w1586,
  some w418, some w41, none, none, some w17, some w51, some w15, none, none, some w246, none, none,
  none, none, none, some w1967, some w319, some w277, none, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w1388, some w1239, some w2993, none, none, none, none,
  none, some w146, some w21, some w1447, none, some w189, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2656,
  none, some w149, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2874
]
private def group26_pathWords59 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 591146415700, 0, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18563504689, 23211909921, 27153439281, 0, 36947060001,
  41397146657, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36947060034, 0, 0, 0, 0, 0, 18625300899, 22588918179, 27181681059,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36947060004, 40922850900, 45507351124, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36947059269, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1115200049, 0, 1737073441, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209446
]⟩

private def group26_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559171735, group26_pathWords59, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group26_pathWords59.checked 17901559171735 = true from checked_of_cells (cells := group26_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w2305, none, some w3, none, some w797, none, some w721, none, some w13, none, none,
  some w26, some w2, some w824, some w636, some w422, some w473, none, some w12, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, some w790, none, none, none, none, none, some w31, none, some w2264,
  none, some w374, none, none, none, none, none, none, some w34, some w2698, none, some w457,
  none, none, none, none, none, none, none, some w2094, none, none, none, none,
  none, none, none, none, none, none, some w2268, none, none, none, none, none,
  none, none, none, none, none, some w2269, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, none, some w1503, some w1902,
  some w80, some w449, none, none, none, some w51, some w15, some w1845, none, some w607, some w85, some w8643,
  none, none, none, none, some w767, none, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, none, some w3163, some w1403, some w546, none, none, none, none,
  none, some w239, some w86, some w4166, some w564, some w739, none, none, none, none, none, none,
  some w232, some w90, some w761, some w13258, none, none, none, none, none, none, none, some w268,
  some w4373, none, none, none, none, none, none, none, none, none, some w337, some w3173,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, some w312,
  none, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1614, none, none, none, some w9162, none, none,
  none, none, none, none, none, none, none, some w2329
]
private def group26_pathWords60 : PathTable 10 := ⟨#[
  0, 169812911425, 0, 298089816865, 0, 434926880545, 0, 591149754145, 0,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 434886056050, 517983327250, 591152960530,
  0, 728121033490, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 728116573780, 0, 0, 0, 0, 0,
  444690800965, 0, 591151964485, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 591152682070, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591151841575, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662336443000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701778438025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 0, 32373957953, 36947060033,
  40926266145, 45507564593, 0, 0, 0, 18630613554, 23211909906, 27793175570, 0,
  36946990098, 40926266130, 45507556370, 0, 0, 0, 0, 22567946659, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36946997780, 40921806420, 45507555860, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36947042629, 40926126405, 45507354949, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40922911830, 45507286070, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41396027687, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43861152376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 1737073426,
  0, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073477, 0, 0, 0, 2741444933, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205366
]⟩

private def group26_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559173679, group26_pathWords60, 3, [1, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group26_pathWords60.checked 17901559173679 = true from checked_of_cells (cells := group26_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, some w59, some w107, none, some w1046, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w97, none, some w801, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w2533, some w14, some w2493, some w1673, some w188,
  some w1483, some w41, none, none, some w17, some w51, some w15, none, some w254, some w246, none, some w1695,
  none, none, none, some w522, none, some w277, none, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w1541, some w1388, some w2214, some w165, none, none, none, none,
  none, some w146, some w21, some w1553, some w160, some w897, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w1355,
  some w35, none, none, none, none, none, none, none, none, none, some w1449, some w37,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2656,
  none, some w149, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2329
]
private def group26_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 517983327265, 591152960545, 0,
  728117957665, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146415700, 0, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18563504689, 23211909921, 27153439281, 32373957921, 36946990113,
  40923190305, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  36947060034, 0, 45507372354, 0, 0, 0, 17807411619, 0, 27181681059,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373957924, 36947060004, 40926122580, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946997829, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861157769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1115200049, 0, 1737073441, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205366
]⟩

private def group26_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559173783, group26_pathWords61, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group26_pathWords61.checked 17901559173783 = true from checked_of_cells (cells := group26_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w137, none, none, some w499, none, none, none, none,
  some w26, some w2, some w136, some w636, none, some w473, none, some w50, none, none, none, some w15517,
  some w4397, some w458, none, none, none, some w56, none, none, none, none, some w27, some w344,
  some w5072, some w3311, none, some w32992, none, none, none, none, none, some w31, some w833, some w19689,
  none, some w5634, none, none, none, none, none, none, some w4200, some w31684, none, some w32991,
  none, none, none, none, none, none, none, some w4648, none, none, none, none,
  none, none, none, none, none, none, some w4653, none, none, none, none, none,
  none, none, none, none, none, some w4657, none, none, none, none, none, none,
  none, none, none, none, none, some w2876, some w130, some w340, some w14, none, none, some w1902,
  some w1299, none, none, none, some w1478, some w359, some w15, some w6455, none, some w11449, some w1091, some w88,
  none, none, none, some w2742, some w767, some w6108, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, some w895, some w11450, some w6502, some w11624, none, none, none, none,
  none, some w400, some w86, some w28130, some w18965, some w739, none, none, none, none, none, none,
  some w1420, some w28120, some w28561, some w8639, none, none, none, none, none, none, none, some w1645,
  some w8583, none, none, none, none, none, none, none, none, none, some w1768, some w9380,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, some w312,
  none, some w894, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5212, none, some w24462, none, none, none, none,
  none, none, none, none, none, some w11134
]
private def group26_pathWords62 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 362514326305, 0, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 434886056050, 0, 591152960530,
  0, 728121033010, 0, 0, 0, 302009256355, 370460297635, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  517983049060, 591147787540, 0, 728117679460, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 591147787285, 0, 728117679205, 0, 0, 0, 0,
  0, 0, 517983049030, 591152682310, 0, 728117679430, 0, 0, 0,
  0, 0, 0, 0, 591147390055, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265218680, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700638848905,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004865, 15729124673, 18916942625, 23211909921, 0, 0, 36947060033,
  41391973697, 0, 0, 0, 15729124370, 18916942610, 23211909906, 26864162930, 0,
  36947059730, 41397146642, 45507564562, 0, 0, 0, 18541414819, 22567946659, 26862913955,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373940564, 36947059988, 41391973652, 45507354964, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36947059733, 41391973397, 45507354949, 0, 0, 0,
  0, 0, 0, 32373940550, 36947042630, 40922912070, 45507354950, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 41391576167, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572600, 43789928056,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 1737073426,
  0, 2271559986, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073429, 0, 2309190165, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309169478
]⟩

private def group26_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559177807, group26_pathWords62, 3, [1, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group26_pathWords62.checked 17901559177807 = true from checked_of_cells (cells := group26_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group26_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w1452, some w1, some w3, some w137, some w182, none, some w107, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w1699, some w97, none, some w10479, none, none, none, none, none, some w4, some w211, some w1176,
  none, some w1913, none, none, none, none, none, none, some w1454, none, none, some w7024,
  none, none, none, none, none, none, none, some w1529, none, none, none, none,
  none, none, none, none, none, none, some w1512, none, none, none, none, none,
  none, none, none, none, none, some w1532, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w4144, none, some w2814,
  some w418, some w41, none, none, some w17, some w359, some w15, none, none, some w246, none, none,
  none, none, none, some w12800, some w3388, some w277, none, none, some w16, some w445, none, none,
  none, none, some w73, some w22, some w352, some w1388, some w343, some w2993, none, none, none, none,
  none, some w146, some w21, some w10245, some w2545, some w189, none, none, none, none, none, none,
  some w321, some w2759, some w9341, some w1487, none, none, none, none, none, none, none, some w376,
  some w2896, none, none, none, none, none, none, none, none, none, some w509, some w3292,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w12479, some w149, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1787, none, none, none, some w3137, none, none,
  none, none, none, none, none, none, none, some w6880
]
private def group26_pathWords63 : PathTable 10 := ⟨#[
  0, 160096098865, 251665994785, 298089816865, 362514326305, 434906896945, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987620, 591146415700, 0, 728117618020, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146415685, 0, 728117617765, 0, 0, 0, 0,
  0, 0, 517982987590, 0, 0, 728117617990, 0, 0, 0,
  0, 0, 0, 0, 591146407015, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249490040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700387190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 26885003825, 0, 36947059745,
  41397146657, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 0,
  36947060034, 0, 0, 0, 0, 0, 18876959139, 23155149219, 27181681059,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36947060004, 41390601812, 45507351124, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36947059749, 41390601797, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650438, 40922850630, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390593127, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774199416,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1383635505, 1737073441, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073445, 0, 0, 0, 2844209445, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209734
]⟩

private def group26_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559177879, group26_pathWords63, 3, [0, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group26_pathWords63.checked 17901559177879 = true from checked_of_cells (cells := group26_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch41 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group26_seed0, group26_seed1, group26_seed2, group26_seed3, group26_seed4, group26_seed5, group26_seed6, group26_seed7, group26_seed8, group26_seed9, group26_seed10, group26_seed11, group26_seed12, group26_seed13, group26_seed14, group26_seed15, group26_seed16, group26_seed17, group26_seed18, group26_seed19, group26_seed20, group26_seed21, group26_seed22, group26_seed23, group26_seed24, group26_seed25, group26_seed26, group26_seed27, group26_seed28, group26_seed29, group26_seed30, group26_seed31, group26_seed32, group26_seed33, group26_seed34, group26_seed35, group26_seed36, group26_seed37, group26_seed38, group26_seed39, group26_seed40, group26_seed41, group26_seed42, group26_seed43, group26_seed44, group26_seed45, group26_seed46, group26_seed47, group26_seed48, group26_seed49, group26_seed50, group26_seed51, group26_seed52, group26_seed53, group26_seed54, group26_seed55, group26_seed56, group26_seed57, group26_seed58, group26_seed59, group26_seed60, group26_seed61, group26_seed62, group26_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end
